module

public import TopComb.TransformationGroups.OrthogonalSpaceFixed
public import TopComb.TransformationGroups.SphereHomogeneous
public import TopComb.TransformationGroups.SpaceOverGluingHomotopy

/-!
# `O(N)`-spaces of frames with a prescribed defect

Explicit models of the `O(N)`-spaces of Exercise V.8 of G. E. Bredon, *Introduction to Compact
Transformation Groups* (Academic Press, 1972), p. 295. For a map `v : X → ℝ^{m+1}` with
`|v(x)| ≤ 1` and `m + 1 ≤ N`, let

  `X(v) = {(x, M) : M an N × (m+1) matrix, Mᵀ M = 1 - v(x) v(x)ᵀ}`,

with `O(N)` acting by multiplication on the left (`TopComb.DefectSpace N v`). Two matrices with
the same `Mᵀ M` differ by an element of `O(N)`, so `X(v)/O(N) = X`; the isotropy group at `(x, M)`
is the group of the matrices fixing the columns of `M`, which span a space of dimension `m + 1`
when `|v(x)| < 1` and `m` when `|v(x)| = 1`. So the orbit types are `O(N)/O(N - m - 1)` and
`O(N)/O(N - m)` (`TopComb.defectSpaceOver`).

* `TopComb.defectRoot v`: the symmetric matrix `A(v) = 1 - (1 + √(1 - |v|²))⁻¹ v vᵀ` with
  `A(v)² = 1 - v vᵀ`, depending continuously on `v`.
* `TopComb.defectSpace_equivalent_of_homotopy`: `X(v₀)` and `X(v₁)` are equivalent over `X` when
  `v₀` and `v₁` are homotopic through maps `v_t` with `|v_t(x)|` independent of `t`.
-/

@[expose] public section

noncomputable section

open Set Metric Function MulAction Matrix unitInterval Module Topology

namespace TopComb

/-! ### Matrices with the same `Mᵀ M` -/

section Gram

variable {N : ℕ} {ι : Type*} [Fintype ι]

/-- **Two `N × r` matrices with `Mᵀ M = M'ᵀ M'` differ by an element of `O(N)`.** -/
theorem exists_orthogonalGroup_mul_eq {M M' : Matrix (Fin N) ι ℝ} (h : Mᵀ * M = M'ᵀ * M') :
    ∃ g : orthogonalGroup (Fin N) ℝ, g.1 * M = M' := by
  classical
  let e := (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm
  let φ : (ι → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) := e.toLinearMap ∘ₗ M.mulVecLin
  let φ' : (ι → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) := e.toLinearMap ∘ₗ M'.mulVecLin
  have hsq : ∀ (L : Matrix (Fin N) ι ℝ) c,
      ‖(WithLp.toLp 2 (L *ᵥ c) : EuclideanSpace ℝ (Fin N))‖ ^ 2 = c ⬝ᵥ ((Lᵀ * L) *ᵥ c) :=
    fun L c => by
      rw [EuclideanSpace.real_norm_sq_eq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose, dotProduct]
      exact Finset.sum_congr rfl fun i _ => pow_two _
  have hn : ∀ c, ‖φ' c‖ = ‖φ c‖ := fun c => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    exact (hsq M' c).trans ((hsq M c).trans (by rw [h])).symm
  have hker : LinearMap.ker φ ≤ LinearMap.ker φ' := fun c hc => by
    rw [LinearMap.mem_ker] at hc ⊢
    rw [← norm_eq_zero, hn, hc, norm_zero]
  let L₀ : LinearMap.range φ →ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
    (LinearMap.ker φ).liftQ φ' hker ∘ₗ φ.quotKerEquivRange.symm.toLinearMap
  have hL₀ : ∀ c (h : φ c ∈ LinearMap.range φ), L₀ ⟨φ c, h⟩ = φ' c := fun c h => by
    simp only [L₀, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  let L₁ : LinearMap.range φ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) :=
    { L₀ with
      norm_map' := fun s => by
        obtain ⟨c, hc⟩ := s.2
        have : s = ⟨φ c, LinearMap.mem_range_self φ c⟩ := Subtype.ext hc.symm
        rw [this]
        change ‖L₀ _‖ = ‖φ c‖
        rw [hL₀, hn] }
  obtain ⟨g, hg⟩ := exists_orthogonalGroup_smul_eq ((L₁.extend).toLinearIsometryEquiv rfl)
  have hgφ : ∀ c, g • φ c = φ' c := fun c => by
    rw [hg]
    change L₁.extend ((⟨φ c, LinearMap.mem_range_self φ c⟩ : LinearMap.range φ) : _) = φ' c
    rw [LinearIsometry.extend_apply]
    exact hL₀ c _
  refine ⟨g, Matrix.ext_of_mulVec_single fun i => ?_⟩
  have := congrArg WithLp.ofLp (hgφ (Pi.single i 1))
  rw [ofLp_orthogonalGroup_smul] at this
  rw [← Matrix.mulVec_mulVec]
  exact this

/-- `gᵀ g = 1` for `g ∈ O(N)`. -/
theorem orthogonalGroup_transpose_mul (g : orthogonalGroup (Fin N) ℝ) : g.1ᵀ * g.1 = 1 := by
  have := (Matrix.mem_orthogonalGroup_iff' (Fin N) ℝ).1 g.2
  exact this

theorem orthogonalGroup_mul_transpose (g : orthogonalGroup (Fin N) ℝ) : g.1 * g.1ᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin N) ℝ).1 g.2

omit [Fintype ι] in
/-- `(gM)ᵀ (gM) = Mᵀ M` for `g ∈ O(N)`. -/
theorem transpose_mul_self_smul (g : orthogonalGroup (Fin N) ℝ) (M : Matrix (Fin N) ι ℝ) :
    (g.1 * M)ᵀ * (g.1 * M) = Mᵀ * M := by
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ g.1, orthogonalGroup_transpose_mul,
    Matrix.one_mul]

/-- **Membership in `O(N - k)`**: the first `k` columns are those of the identity. -/
theorem mem_orthogonalStabilizer_iff {k : ℕ} {g : orthogonalGroup (Fin N) ℝ} :
    g ∈ orthogonalStabilizer N k ↔
      ∀ i j : Fin N, (j : ℕ) < k → g.1 i j = (1 : Matrix (Fin N) (Fin N) ℝ) i j := by
  have key : ∀ j : Fin N, g • EuclideanSpace.single j (1 : ℝ) = EuclideanSpace.single j 1 ↔
      ∀ i, g.1 i j = (1 : Matrix (Fin N) (Fin N) ℝ) i j := fun j => by
    rw [← (WithLp.ofLp_injective 2).eq_iff, ofLp_orthogonalGroup_smul, funext_iff]
    refine forall_congr' fun i => ?_
    change (g.1 *ᵥ Pi.single j 1) i = (Pi.single j 1 : Fin N → ℝ) i ↔ _
    rw [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.one_apply, Pi.single_apply]
  simp only [orthogonalStabilizer, Subgroup.mem_iInf, mem_stabilizer_iff, key]
  exact ⟨fun h i j hj => h j hj i, fun h j hj i => h i j hj⟩

variable (N) in
/-- The `N × r` matrix whose first `k` columns are `e₀, …, e_{k-1}` and whose other columns
vanish. -/
def frameMatrix (r k : ℕ) : Matrix (Fin N) (Fin r) ℝ :=
  Matrix.of fun i c => if (i : ℕ) = c ∧ (c : ℕ) < k then 1 else 0

theorem frameMatrix_apply {r k : ℕ} (i : Fin N) (c : Fin r) :
    frameMatrix N r k i c = if (i : ℕ) = c ∧ (c : ℕ) < k then 1 else 0 :=
  rfl

theorem mul_frameMatrix_apply {r k : ℕ} (hr : r ≤ N) {l : ℕ} (A : Matrix (Fin l) (Fin N) ℝ)
    (i : Fin l) (c : Fin r) :
    (A * frameMatrix N r k) i c = if (c : ℕ) < k then A i (Fin.castLE hr c) else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE hr c)]
  · rw [frameMatrix_apply]
    by_cases hc : (c : ℕ) < k <;> simp [hc]
  · intro j _ hj
    rw [frameMatrix_apply, ite_eq_right, mul_zero]
    exact fun h => hj (Fin.ext h.1)
  · simp

theorem transpose_frameMatrix_mul {r k : ℕ} (hr : r ≤ N) :
    (frameMatrix N r k)ᵀ * frameMatrix N r k =
      Matrix.diagonal fun c : Fin r => if (c : ℕ) < k then 1 else 0 := by
  ext a c
  rw [mul_frameMatrix_apply hr, transpose_apply, frameMatrix_apply, diagonal_apply]
  by_cases hac : a = c
  · subst hac
    by_cases ha : (a : ℕ) < k <;> simp [ha]
  · have : ¬ (c : ℕ) = a := fun h => hac (Fin.ext h.symm)
    simp [hac, this]

/-- `g F = F` for the frame `F = (e₀, …, e_{k-1}, 0, …)` exactly when `g ∈ O(N - k)`. -/
theorem mul_frameMatrix_eq_iff {r k : ℕ} (hr : r ≤ N) (hk : k ≤ r)
    {g : orthogonalGroup (Fin N) ℝ} :
    g.1 * frameMatrix N r k = frameMatrix N r k ↔ g ∈ orthogonalStabilizer N k := by
  rw [mem_orthogonalStabilizer_iff, ← Matrix.ext_iff]
  constructor
  · intro h i j hj
    have := h i ⟨j, hj.trans_le hk⟩
    rw [mul_frameMatrix_apply hr, ite_eq_left hj, frameMatrix_apply] at this
    rw [Matrix.one_apply]
    refine this.trans (if_congr ?_ rfl rfl)
    exact ⟨fun h => Fin.ext h.1, fun h => ⟨congrArg _ h, hj⟩⟩
  · intro h i c
    rw [mul_frameMatrix_apply hr, frameMatrix_apply]
    by_cases hc : (c : ℕ) < k
    · rw [ite_eq_left hc, h i _ hc, Matrix.one_apply]
      refine if_congr ?_ rfl rfl
      exact ⟨fun h => ⟨congrArg Fin.val h, hc⟩, fun h => Fin.ext h.1⟩
    · rw [ite_eq_right hc, ite_eq_right fun h => hc h.2]

end Gram

/-! ### The square root of `1 - v vᵀ` -/

section Root

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix `v vᵀ`. -/
def outer (v : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  vecMulVec v.ofLp v.ofLp

omit [Fintype ι] [DecidableEq ι] in
theorem outer_apply (v : EuclideanSpace ℝ ι) (i j : ι) : outer v i j = v i * v j :=
  rfl

omit [DecidableEq ι] in
theorem dotProduct_self_eq_norm_sq (v : EuclideanSpace ℝ ι) : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ => (pow_two _).symm

omit [DecidableEq ι] in
theorem outer_mul_outer (v : EuclideanSpace ℝ ι) : outer v * outer v = ‖v‖ ^ 2 • outer v := by
  rw [outer, vecMulVec_mul_vecMulVec, dotProduct_self_eq_norm_sq, vecMulVec_smul]

omit [Fintype ι] [DecidableEq ι] in
theorem outer_neg (v : EuclideanSpace ℝ ι) : outer (-v) = outer v := by
  ext i j
  rw [outer_apply, outer_apply]
  exact neg_mul_neg _ _

omit [Fintype ι] [DecidableEq ι] in
theorem transpose_outer (v : EuclideanSpace ℝ ι) : (outer v)ᵀ = outer v := by
  ext i j
  rw [transpose_apply, outer_apply, outer_apply, mul_comm]

omit [DecidableEq ι] in
theorem outer_mulVec (v w : EuclideanSpace ℝ ι) :
    outer v *ᵥ w.ofLp = (v.ofLp ⬝ᵥ w.ofLp) • v.ofLp := by
  rw [outer, vecMulVec_mulVec]
  ext i
  simp [mul_comm]

omit [Fintype ι] [DecidableEq ι] in
theorem continuous_outer : Continuous (outer : EuclideanSpace ℝ ι → Matrix ι ι ℝ) :=
  (PiLp.continuous_ofLp 2 _).matrix_vecMulVec (PiLp.continuous_ofLp 2 _)

/-- The coefficient `(1 + √(1 - |v|²))⁻¹`. -/
def rootCoeff (v : EuclideanSpace ℝ ι) : ℝ :=
  (1 + Real.sqrt (1 - ‖v‖ ^ 2))⁻¹

omit [DecidableEq ι] in
theorem rootCoeff_mul (v : EuclideanSpace ℝ ι) :
    rootCoeff v * (1 + Real.sqrt (1 - ‖v‖ ^ 2)) = 1 :=
  inv_mul_cancel₀ (by positivity)

omit [DecidableEq ι] in
theorem rootCoeff_mul_norm_sq {v : EuclideanSpace ℝ ι} (hv : ‖v‖ ≤ 1) :
    rootCoeff v * ‖v‖ ^ 2 = 1 - Real.sqrt (1 - ‖v‖ ^ 2) := by
  have h := rootCoeff_mul v
  have hs := Real.sq_sqrt (show 0 ≤ 1 - ‖v‖ ^ 2 by nlinarith [norm_nonneg v])
  linear_combination (1 - Real.sqrt (1 - ‖v‖ ^ 2)) * h + rootCoeff v * hs

/-- **The square root `A(v) = 1 - (1 + √(1 - |v|²))⁻¹ v vᵀ`** of `1 - v vᵀ`, for `|v| ≤ 1`. -/
def defectRoot (v : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  1 - rootCoeff v • outer v

theorem transpose_defectRoot (v : EuclideanSpace ℝ ι) : (defectRoot v)ᵀ = defectRoot v := by
  rw [defectRoot, transpose_sub, transpose_one, transpose_smul, transpose_outer]

theorem defectRoot_neg (v : EuclideanSpace ℝ ι) : defectRoot (-v) = defectRoot v := by
  rw [defectRoot, defectRoot, outer_neg, rootCoeff, rootCoeff, norm_neg]

theorem defectRoot_mul_self {v : EuclideanSpace ℝ ι} (hv : ‖v‖ ≤ 1) :
    defectRoot v * defectRoot v = 1 - outer v := by
  have h1 := rootCoeff_mul_norm_sq hv
  have h2 := rootCoeff_mul v
  have h : rootCoeff v * rootCoeff v * ‖v‖ ^ 2 - rootCoeff v - rootCoeff v = -1 := by
    linear_combination rootCoeff v * h1 - h2
  rw [defectRoot, sub_mul, one_mul, mul_sub, mul_one, smul_mul_smul_comm, outer_mul_outer,
    smul_smul]
  have h3 := congrArg (· • outer v) h
  simp only [sub_smul, neg_smul, one_smul] at h3
  rw [sub_eq_add_neg _ (outer v), ← h3]
  abel

theorem continuous_defectRoot :
    Continuous (defectRoot : EuclideanSpace ℝ ι → Matrix ι ι ℝ) := by
  have h : Continuous (rootCoeff : EuclideanSpace ℝ ι → ℝ) :=
    (by fun_prop : Continuous fun v : EuclideanSpace ℝ ι =>
      1 + Real.sqrt (1 - ‖v‖ ^ 2)).inv₀ fun v => by positivity
  exact continuous_const.sub (h.smul continuous_outer)

/-- For `|v| < 1` the matrix `A(v)` is invertible. -/
theorem isUnit_defectRoot {v : EuclideanSpace ℝ ι} (hv : ‖v‖ < 1) : IsUnit (defectRoot v) := by
  have hs : 0 < Real.sqrt (1 - ‖v‖ ^ 2) := Real.sqrt_pos.2 (by nlinarith [norm_nonneg v])
  have h1 := rootCoeff_mul_norm_sq hv.le
  refine IsUnit.of_mul_eq_one (1 + (rootCoeff v / Real.sqrt (1 - ‖v‖ ^ 2)) • outer v) ?_
  have h : rootCoeff v / Real.sqrt (1 - ‖v‖ ^ 2) - rootCoeff v -
      rootCoeff v * (rootCoeff v / Real.sqrt (1 - ‖v‖ ^ 2)) * ‖v‖ ^ 2 = 0 := by
    have : rootCoeff v * (rootCoeff v / Real.sqrt (1 - ‖v‖ ^ 2)) * ‖v‖ ^ 2 =
        rootCoeff v / Real.sqrt (1 - ‖v‖ ^ 2) * (1 - Real.sqrt (1 - ‖v‖ ^ 2)) := by
      rw [← h1]
      ring
    rw [this]
    field_simp
    ring
  rw [defectRoot, sub_mul, one_mul, mul_add, mul_one, smul_mul_smul_comm, outer_mul_outer,
    smul_smul]
  have h3 := congrArg (· • outer v) h
  simp only [sub_smul, zero_smul] at h3
  rw [← sub_eq_zero, ← h3]
  abel

/-- **`O(r)` acts transitively on the unit vectors.** -/
theorem exists_orthogonalGroup_smul_eq_of_norm {m : ℕ} {v w : EuclideanSpace ℝ (Fin (m + 1))}
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) : ∃ g : orthogonalGroup (Fin (m + 1)) ℝ, g • v = w := by
  have h := orbit_single_zero_eq_sphere m
  obtain ⟨a, ha⟩ : v ∈ orbit (orthogonalGroup (Fin (m + 1)) ℝ) (sphereBasePoint m) :=
    h ▸ mem_sphere_zero_iff_norm.2 hv
  obtain ⟨b, hb⟩ : w ∈ orbit (orthogonalGroup (Fin (m + 1)) ℝ) (sphereBasePoint m) :=
    h ▸ mem_sphere_zero_iff_norm.2 hw
  refine ⟨b * a⁻¹, ?_⟩
  rw [← ha, ← hb]
  change (b * a⁻¹) • a • _ = b • _
  rw [mul_smul, inv_smul_smul]

/-- `g (v vᵀ) gᵀ = (gv)(gv)ᵀ`. -/
theorem mul_outer_mul_transpose {r : ℕ} (g : orthogonalGroup (Fin r) ℝ)
    (v : EuclideanSpace ℝ (Fin r)) : g.1 * outer v * g.1ᵀ = outer (g • v) := by
  rw [outer, outer, ofLp_orthogonalGroup_smul, mul_vecMulVec, vecMulVec_mul, vecMul_transpose]

/-- The last unit vector of `ℝ^{m+1}`. -/
def lastVector (m : ℕ) : EuclideanSpace ℝ (Fin (m + 1)) :=
  EuclideanSpace.single (Fin.last m) 1

theorem norm_lastVector (m : ℕ) : ‖lastVector m‖ = 1 := by
  simp [lastVector]

theorem one_sub_outer_lastVector (m : ℕ) :
    (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) - outer (lastVector m) =
      Matrix.diagonal fun c : Fin (m + 1) => if (c : ℕ) < m then 1 else 0 := by
  ext a c
  rw [Matrix.sub_apply, outer_apply, diagonal_apply, Matrix.one_apply]
  have h : ∀ a : Fin (m + 1), (a : ℕ) < m ↔ a ≠ Fin.last m := fun a => by
    rw [Ne, Fin.ext_iff, Fin.val_last]
    have := a.2
    omega
  by_cases hac : a = c
  · subst hac
    by_cases ha : a = Fin.last m <;> simp [lastVector, h, ha]
  · by_cases ha : a = Fin.last m
    · subst ha
      simp [lastVector, hac, Ne.symm hac]
    · simp [lastVector, hac, ha]

end Root

/-! ### The space `X(v)` -/

section Space

variable {N m : ℕ} {X : Type*} [TopologicalSpace X]

variable (N) in
/-- **The space `X(v)`** of the pairs `(x, M)` with `M` an `N × (m+1)` matrix and
`Mᵀ M = 1 - v(x) v(x)ᵀ`. -/
def DefectSpace (v : C(X, EuclideanSpace ℝ (Fin (m + 1)))) : Type _ :=
  {p : X × Matrix (Fin N) (Fin (m + 1)) ℝ // p.2ᵀ * p.2 = 1 - outer (v p.1)}

namespace DefectSpace

variable {v : C(X, EuclideanSpace ℝ (Fin (m + 1)))}

instance : TopologicalSpace (DefectSpace N v) :=
  instTopologicalSpaceSubtype

/-- The point `(x, M)`. -/
def mk (x : X) (M : Matrix (Fin N) (Fin (m + 1)) ℝ) (h : Mᵀ * M = 1 - outer (v x)) :
    DefectSpace N v :=
  ⟨(x, M), h⟩

/-- The point `x` under `(x, M)`. -/
def base (p : DefectSpace N v) : X := p.1.1

/-- The matrix `M` of `(x, M)`. -/
def mat (p : DefectSpace N v) : Matrix (Fin N) (Fin (m + 1)) ℝ := p.1.2

theorem base_mk (x : X) (M : Matrix (Fin N) (Fin (m + 1)) ℝ) (h : Mᵀ * M = 1 - outer (v x)) :
    (mk x M h).base = x :=
  rfl

theorem mat_mk (x : X) (M : Matrix (Fin N) (Fin (m + 1)) ℝ) (h : Mᵀ * M = 1 - outer (v x)) :
    (mk x M h).mat = M :=
  rfl

theorem transpose_mat_mul (p : DefectSpace N v) : p.matᵀ * p.mat = 1 - outer (v p.base) :=
  p.2

@[ext]
theorem ext {p q : DefectSpace N v} (h₁ : p.base = q.base) (h₂ : p.mat = q.mat) : p = q :=
  Subtype.ext (Prod.ext h₁ h₂)

theorem continuous_base : Continuous (base : DefectSpace N v → X) :=
  continuous_fst.comp continuous_subtype_val

theorem continuous_mat : Continuous (mat : DefectSpace N v → _) :=
  continuous_snd.comp continuous_subtype_val

theorem continuous_mk {Z : Type*} [TopologicalSpace Z] {f : Z → X}
    {M : Z → Matrix (Fin N) (Fin (m + 1)) ℝ} (hf : Continuous f) (hM : Continuous M)
    (h : ∀ z, (M z)ᵀ * M z = 1 - outer (v (f z))) : Continuous fun z => mk (f z) (M z) (h z) :=
  (hf.prodMk hM).subtype_mk _

instance [T2Space X] : T2Space (DefectSpace N v) :=
  inferInstanceAs (T2Space (Subtype _))

theorem isClosed_setOf : IsClosed {p : X × Matrix (Fin N) (Fin (m + 1)) ℝ |
    p.2ᵀ * p.2 = 1 - outer (v p.1)} :=
  isClosed_eq (continuous_snd.matrix_transpose.matrix_mul continuous_snd)
    (continuous_const.sub (continuous_outer.comp (v.continuous.comp continuous_fst)))

/-- The entries of `M` lie in `[-1, 1]`. -/
theorem abs_mat_le (p : DefectSpace N v) (i : Fin N) (c : Fin (m + 1)) : |p.mat i c| ≤ 1 := by
  have h := congrFun (congrFun p.transpose_mat_mul c) c
  rw [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply_eq, outer_apply] at h
  have h1 : p.mat i c * p.mat i c ≤ ∑ j, p.matᵀ c j * p.mat j c :=
    Finset.single_le_sum (f := fun j => p.matᵀ c j * p.mat j c)
      (fun j _ => mul_self_nonneg (p.mat j c)) (Finset.mem_univ i)
  rw [h] at h1
  refine abs_le_one_iff_mul_self_le_one.2 (h1.trans ?_)
  linarith [mul_self_nonneg (v p.base c)]

instance [CompactSpace X] : CompactSpace (DefectSpace N v) := by
  have hK : IsCompact ((univ : Set X) ×ˢ (Set.pi univ fun _ => Set.pi univ fun _ => Icc (-1) 1 :
      Set (Matrix (Fin N) (Fin (m + 1)) ℝ))) :=
    isCompact_univ.prod (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc)
  refine isCompact_iff_compactSpace.1 (hK.of_isClosed_subset (isClosed_setOf (v := v)) ?_)
  intro p hp
  exact ⟨mem_univ _, fun i _ c _ => abs_le.1 (abs_mat_le (⟨p, hp⟩ : DefectSpace N v) i c)⟩

/-! #### The action of `O(N)` -/

/-- **`O(N)` acts on `X(v)`** by `g • (x, M) = (x, gM)`. -/
instance : MulAction (orthogonalGroup (Fin N) ℝ) (DefectSpace N v) where
  smul g p := mk p.base (g.1 * p.mat) ((transpose_mul_self_smul g _).trans p.transpose_mat_mul)
  one_smul _ := ext rfl (Matrix.one_mul _)
  mul_smul g h p := ext rfl (Matrix.mul_assoc g.1 h.1 p.mat)

theorem base_smul (g : orthogonalGroup (Fin N) ℝ) (p : DefectSpace N v) :
    (g • p).base = p.base :=
  rfl

theorem mat_smul (g : orthogonalGroup (Fin N) ℝ) (p : DefectSpace N v) :
    (g • p).mat = g.1 * p.mat :=
  rfl

instance : ContinuousSMul (orthogonalGroup (Fin N) ℝ) (DefectSpace N v) :=
  ⟨continuous_mk (continuous_base.comp continuous_snd)
    ((continuous_subtype_val.comp continuous_fst).matrix_mul (continuous_mat.comp continuous_snd))
    fun z => (transpose_mul_self_smul z.1 _).trans z.2.transpose_mat_mul⟩

/-- **The orbits are the fibres of `X(v) → X`.** -/
theorem exists_smul_eq {p q : DefectSpace N v} (h : p.base = q.base) :
    ∃ g : orthogonalGroup (Fin N) ℝ, g • p = q := by
  obtain ⟨g, hg⟩ := exists_orthogonalGroup_mul_eq (M := p.mat) (M' := q.mat) (by
    rw [transpose_mat_mul, transpose_mat_mul, h])
  exact ⟨g, ext h hg⟩

/-- `(JA(w))ᵀ (JA(w)) = 1 - w wᵀ` for the frame `J = (e₀, …, e_m)`. -/
theorem transpose_frame_mul_defectRoot_mul (hN : m + 1 ≤ N) {w : EuclideanSpace ℝ (Fin (m + 1))}
    (hw : ‖w‖ ≤ 1) : (frameMatrix N (m + 1) (m + 1) * defectRoot w)ᵀ *
      (frameMatrix N (m + 1) (m + 1) * defectRoot w) = 1 - outer w := by
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (defectRoot w),
    transpose_frameMatrix_mul hN]
  have : (Matrix.diagonal fun c : Fin (m + 1) => if (c : ℕ) < m + 1 then (1 : ℝ) else 0) = 1 := by
    rw [← Matrix.diagonal_one]
    exact congrArg _ (funext fun c => ite_eq_left c.2)
  rw [this, Matrix.one_mul, transpose_defectRoot, defectRoot_mul_self hw]

/-- **The section `x ↦ (x, J A(v(x)))`** of `X(v) → X`, for `J = (e₀, …, e_m)`. -/
def sect (hN : m + 1 ≤ N) (hv : ∀ x, ‖v x‖ ≤ 1) : C(X, DefectSpace N v) :=
  ⟨fun x => mk x (frameMatrix N (m + 1) (m + 1) * defectRoot (v x))
      (transpose_frame_mul_defectRoot_mul hN (hv x)),
    continuous_mk continuous_id (continuous_const.matrix_mul
      (continuous_defectRoot.comp v.continuous))
      fun x => transpose_frame_mul_defectRoot_mul hN (hv x)⟩

theorem base_sect (hN : m + 1 ≤ N) (hv : ∀ x, ‖v x‖ ≤ 1) (x : X) :
    (sect hN hv x).base = x :=
  rfl

theorem mat_sect (hN : m + 1 ≤ N) (hv : ∀ x, ‖v x‖ ≤ 1) (x : X) :
    (sect hN hv x).mat = frameMatrix N (m + 1) (m + 1) * defectRoot (v x) :=
  rfl

/-- The isotropy group at `(x, M)` when `Cᵀ (Mᵀ M) C = diag(1, …, 1, 0, …, 0)` for an invertible
`C`, with `k` ones: it is conjugate to `O(N - k)`. -/
theorem orbitTypeOf_eq_of_isUnit (hN : m + 1 ≤ N) {k : ℕ} (hk : k ≤ m + 1) (p : DefectSpace N v)
    {C : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hC : IsUnit C)
    (h : Cᵀ * (1 - outer (v p.base)) * C =
      Matrix.diagonal fun c : Fin (m + 1) => if (c : ℕ) < k then 1 else 0) :
    orbitTypeOf (orthogonalGroup (Fin N) ℝ) p = OrbitType.mk (orthogonalStabilizer N k) := by
  obtain ⟨a, ha⟩ := exists_orthogonalGroup_mul_eq (M := p.mat * C)
    (M' := frameMatrix N (m + 1) k) (by
      rw [transpose_frameMatrix_mul hN, ← h, ← p.transpose_mat_mul, transpose_mul]
      simp only [Matrix.mul_assoc])
  refine orbitType_mk_eq_mk_iff.2 ⟨a, ?_⟩
  ext g
  rw [← mul_frameMatrix_eq_iff hN hk, ← ha, Subgroup.mem_map]
  have hC' : ∀ {A B : Matrix (Fin N) (Fin (m + 1)) ℝ}, A * C = B * C → A = B := fun {A B} hAB => by
    obtain ⟨D, hD⟩ := hC.exists_right_inv
    rw [← Matrix.mul_one A, ← hD, ← Matrix.mul_assoc, hAB, Matrix.mul_assoc, hD, Matrix.mul_one]
  constructor
  · rintro ⟨b, hb, rfl⟩
    have hb' : b.1 * p.mat = p.mat := (mat_smul b p).symm.trans (congrArg mat hb)
    change (a * b * a⁻¹ : orthogonalGroup (Fin N) ℝ).1 * (a.1 * (p.mat * C)) = _
    change (a.1 * b.1 * a.1ᵀ) * (a.1 * (p.mat * C)) = _
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc a.1ᵀ, orthogonalGroup_transpose_mul, Matrix.one_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc b.1, hb']
  · intro hg
    refine ⟨a⁻¹ * g * a, ?_, ?_⟩
    · refine ext rfl (hC' ?_)
      rw [mat_smul]
      change (a.1ᵀ * g.1 * a.1) * p.mat * C = p.mat * C
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, hg, ← Matrix.mul_assoc,
        orthogonalGroup_transpose_mul, Matrix.one_mul]
    · change a * (a⁻¹ * g * a) * a⁻¹ = g
      group

/-- The orbit type `O(N)/O(N - m)` at `|v(x)| = 1`. -/
theorem orbitTypeOf_of_norm_eq (hN : m + 1 ≤ N) (p : DefectSpace N v) (hp : ‖v p.base‖ = 1) :
    orbitTypeOf (orthogonalGroup (Fin N) ℝ) p = OrbitType.mk (orthogonalStabilizer N m) := by
  obtain ⟨g, hg⟩ := exists_orthogonalGroup_smul_eq_of_norm hp (norm_lastVector m)
  refine orbitTypeOf_eq_of_isUnit hN (Nat.le_succ m) p (C := g.1ᵀ)
    (IsUnit.of_mul_eq_one _ (orthogonalGroup_transpose_mul g)) ?_
  rw [transpose_transpose, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    orthogonalGroup_mul_transpose, mul_outer_mul_transpose, hg, one_sub_outer_lastVector]

/-- The orbit type `O(N)/O(N - m - 1)` at `|v(x)| < 1`. -/
theorem orbitTypeOf_of_norm_lt (hN : m + 1 ≤ N) (p : DefectSpace N v) (hp : ‖v p.base‖ < 1) :
    orbitTypeOf (orthogonalGroup (Fin N) ℝ) p =
      OrbitType.mk (orthogonalStabilizer N (m + 1)) := by
  obtain ⟨D, hD⟩ := (isUnit_defectRoot hp).exists_right_inv
  have hD' : D * defectRoot (v p.base) = 1 := mul_eq_one_comm.1 hD
  refine orbitTypeOf_eq_of_isUnit hN le_rfl p (C := D) (IsUnit.of_mul_eq_one _ hD') ?_
  have h1 : Dᵀ * defectRoot (v p.base) = 1 := by
    rw [← transpose_defectRoot, ← transpose_mul, hD, transpose_one]
  rw [← defectRoot_mul_self hp.le, ← Matrix.mul_assoc, h1, Matrix.one_mul, hD,
    ← Matrix.diagonal_one]
  exact congrArg _ (funext fun c => (ite_eq_left c.2).symm)

end DefectSpace

/-- **`X(v)` as an `O(N)`-space over `X`**: `X(v)/O(N) ≅ X`, with orbit type `O(N)/O(N - m)` where
`|v(x)| = 1` and `O(N)/O(N - m - 1)` where `|v(x)| < 1`. -/
def defectSpaceOver [CompactSpace X] [T2Space X] (hN : m + 1 ≤ N)
    (v : C(X, EuclideanSpace ℝ (Fin (m + 1)))) (hv : ∀ x, ‖v x‖ ≤ 1)
    {τ : X → OrbitType (orthogonalGroup (Fin N) ℝ)}
    (h₁ : ∀ x, ‖v x‖ = 1 → τ x = OrbitType.mk (orthogonalStabilizer N m))
    (h₂ : ∀ x, ‖v x‖ < 1 → τ x = OrbitType.mk (orthogonalStabilizer N (m + 1))) :
    SpaceOver τ (DefectSpace N v) where
  homeo := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (Quotient.lift (DefectSpace.base (N := N) (v := v)) fun p q hpq => by
        obtain ⟨g, rfl⟩ := mem_orbit_iff.1 (orbitRel_apply.1 hpq)
        exact DefectSpace.base_smul g q)
      ⟨fun a b hab => by
        induction a using Quotient.inductionOn with
        | h p =>
        induction b using Quotient.inductionOn with
        | h q =>
        obtain ⟨g, hg⟩ := DefectSpace.exists_smul_eq (p := q) (q := p) hab.symm
        exact Quotient.sound (orbitRel_apply.2 ⟨g, hg⟩),
      fun x => ⟨Quotient.mk _ (DefectSpace.sect hN hv x), rfl⟩⟩)
    (DefectSpace.continuous_base.quotient_lift _)
  orbitStructure_homeo q := by
    induction q using Quotient.inductionOn with
    | h p =>
    change τ p.base = orbitTypeOf _ p
    rcases (hv p.base).lt_or_eq with h | h
    · rw [h₂ _ h, DefectSpace.orbitTypeOf_of_norm_lt hN p h]
    · rw [h₁ _ h, DefectSpace.orbitTypeOf_of_norm_eq hN p h]

theorem defectSpaceOver_proj [CompactSpace X] [T2Space X] (hN : m + 1 ≤ N)
    (v : C(X, EuclideanSpace ℝ (Fin (m + 1)))) (hv : ∀ x, ‖v x‖ ≤ 1)
    {τ : X → OrbitType (orthogonalGroup (Fin N) ℝ)}
    (h₁ : ∀ x, ‖v x‖ = 1 → τ x = OrbitType.mk (orthogonalStabilizer N m))
    (h₂ : ∀ x, ‖v x‖ < 1 → τ x = OrbitType.mk (orthogonalStabilizer N (m + 1)))
    (p : DefectSpace N v) : (defectSpaceOver hN v hv h₁ h₂).proj p = p.base :=
  rfl

/-- **Homotopic families give equivalent spaces.** Let `V : X × I → ℝ^{m+1}` be a map with
`|V(x, t)| ≤ 1` independent of `t`. Then `X(V(·, 0))` and `X(V(·, 1))` are equivalent over `X`:
`X(V)` is an `O(N)`-space over `X × I` with orbit types constant along `{x} × I`, so it is a
product with `I` (Bredon, *Introduction to Compact Transformation Groups*, Theorem II.7.1,
p. 93). -/
theorem defectSpace_equivalent_of_homotopy [CompactSpace X] [T2Space X]
    (hX : HereditarilyParacompact X) (hN : m + 1 ≤ N)
    (V : C(X × I, EuclideanSpace ℝ (Fin (m + 1)))) {v₀ v₁ : C(X, EuclideanSpace ℝ (Fin (m + 1)))}
    (hV₀ : ∀ x, V (x, 0) = v₀ x) (hV₁ : ∀ x, V (x, 1) = v₁ x) (hV : ∀ x t, ‖V (x, t)‖ = ‖v₀ x‖)
    {τ : X → OrbitType (orthogonalGroup (Fin N) ℝ)} (s₀ : SpaceOver τ (DefectSpace N v₀))
    (s₁ : SpaceOver τ (DefectSpace N v₁)) (hs₀ : ∀ p, s₀.proj p = p.base)
    (hs₁ : ∀ p, s₁.proj p = p.base) (hv : ∀ x, ‖v₀ x‖ ≤ 1) : s₀.Equivalent s₁ := by
  have hG := isFiniteDimRealLieGroup_orthogonalGroup N
  have hVle : ∀ z, ‖V z‖ ≤ 1 := fun z => (hV z.1 z.2).trans_le (hv z.1)
  classical
  let κ : X × I → OrbitType (orthogonalGroup (Fin N) ℝ) := fun z =>
    if ‖V z‖ = 1 then OrbitType.mk (orthogonalStabilizer N m)
    else OrbitType.mk (orthogonalStabilizer N (m + 1))
  let s := defectSpaceOver hN V hVle (τ := κ) (fun z hz => ite_eq_left hz)
    fun z hz => ite_eq_right hz.ne
  have hκ : ∀ (x : X) (t t' : I), κ (x, t) = κ (x, t') := fun x t t' => by
    simp only [κ, hV]
  have hsp : ∀ p, s.homeo (Quotient.mk _ p) = p.base := fun _ => rfl
  obtain ⟨φ, hφs, hφp, -⟩ := exists_homeomorph_levelZero_prod hG hX s.homeo fun p q hpq => by
    have h1 : p.base.1 = q.base.1 := hpq
    rw [s.orbitTypeOf_eq, s.orbitTypeOf_eq]
    change κ (p.base.1, p.base.2) = κ (q.base.1, q.base.2)
    rw [h1]
    exact hκ _ _ _
  -- the inclusion of `X(v₀)` as the part over `X × {0}`
  let i₀ : DefectSpace N v₀ → levelZero s.homeo := fun p =>
    ⟨DefectSpace.mk (p.base, 0) p.mat (by rw [hV₀, p.transpose_mat_mul]), rfl⟩
  have hi₀c : Continuous i₀ := (DefectSpace.continuous_mk
    (DefectSpace.continuous_base.prodMk continuous_const) DefectSpace.continuous_mat
      fun p => by rw [hV₀, p.transpose_mat_mul]).subtype_mk _
  have hi₀s : ∀ (g : orthogonalGroup (Fin N) ℝ) p, i₀ (g • p) = g • i₀ p := fun g p => rfl
  let j : DefectSpace N v₀ → DefectSpace N V := fun p => φ.symm (i₀ p, 1)
  have hj : Continuous j := φ.symm.continuous.comp (hi₀c.prodMk continuous_const)
  have hjb : ∀ p, (j p).base = (p.base, 1) := fun p => by
    have h := hφp (j p)
    rw [hsp] at h
    simp only [j, φ.apply_symm_apply] at h
    exact h
  have hjs : ∀ (g : orthogonalGroup (Fin N) ℝ) p, j (g • p) = g • j p := fun g p => by
    apply φ.injective
    rw [hφs]
    simp only [j, φ.apply_symm_apply, hi₀s]
  have hjm : ∀ p, (j p).matᵀ * (j p).mat = 1 - outer (v₁ p.base) := fun p => by
    rw [(j p).transpose_mat_mul, hjb, hV₁]
  let F : EquivariantMap (orthogonalGroup (Fin N) ℝ) (DefectSpace N v₀) (DefectSpace N v₁) :=
    ⟨⟨fun p => DefectSpace.mk p.base (j p).mat (hjm p),
      DefectSpace.continuous_mk DefectSpace.continuous_base (DefectSpace.continuous_mat.comp hj)
        hjm⟩, fun g p => DefectSpace.ext rfl
      (show (j (g • p)).mat = (g • j p).mat by rw [hjs])⟩
  exact SpaceOver.equivalent_of_map s₀ s₁ F fun p => (hs₁ _).trans (hs₀ p).symm

end Space

end TopComb
