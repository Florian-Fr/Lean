module

public import TopComb.TransformationGroups.OverHigherDisksCone
public import TauCeti.Topology.Algebra.OrthogonalGroup

/-!
# The homotopy class `±[φ]` is an invariant of the `O(N)`-space `X_φ`

If the `O(N)`-spaces `X_φ` and `X_ψ` over `D^{k+1}` of two maps `φ, ψ : S^k → S^m`, `k ≥ 1`, `m`
even, are equivalent over `D^{k+1}`, then `φ` is homotopic to `ψ` or to `-ψ`
(`TopComb.homotopic_or_of_coneSpaceOver_equivalent`). This is the injectivity in Exercise V.8 of
G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), p. 295.

An equivalence `θ` sends the section `(x, J A(v_φ(x)))` of `X_φ` to points `(x, J L(x))` of `X_ψ`,
as these are fixed by the matrix `diag(1, …, 1, -1, …, -1)`. For `|x| < 1` the matrix
`B(x) = L(x) A(v_ψ(x))⁻¹` is orthogonal. From `L(b)ᵀ φ(b) = 0` for `|b| = 1` one gets
`⟨φ(b), B(tb) ψ(b)⟩ ≠ 0` for `t < 1` close to `1`, so `b ↦ B(tb) ψ(b)` is homotopic to `φ` or to
`-φ`. It is also homotopic to `B(0) ψ`, and `B(0)` or `-B(0)` is joined to `1` in `O(m + 1)`.
-/

@[expose] public section

noncomputable section

open Set Metric Function MulAction Matrix unitInterval Module Topology Filter

namespace TopComb

variable {k m N : ℕ}

/-- The disk `D^{k+1}`. -/
local notation "𝔻" k => closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1

/-- The sphere `S^k`. -/
local notation "𝕊" k => sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1

/-! ### Homotopies of maps to spheres -/

section Homotopies

variable {B : Type*} [TopologicalSpace B]

/-- **The straight line homotopy**: maps `f, g : B → S^m` with `⟨f, g⟩ > 0` are homotopic. -/
theorem homotopic_of_inner_pos {f g : C(B, 𝕊 m)} (h : ∀ b, 0 < inner ℝ (f b).1 (g b).1) :
    f.Homotopic g := by
  let ℓ : I × B → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun p => (1 - (p.1 : ℝ)) • (f p.2).1 + (p.1 : ℝ) • (g p.2).1
  have hℓc : Continuous ℓ := by fun_prop
  have hℓ : ∀ p, ℓ p ≠ 0 := fun p hp => by
    have h1 : inner ℝ (f p.2).1 (ℓ p) = 0 := by rw [hp, inner_zero_right]
    rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere] at h1
    have h2 := h p.2
    rcases p.1.2.1.eq_or_lt with h3 | h3
    · rw [← h3] at h1
      norm_num at h1
    · nlinarith [p.1.2.2, mul_pos h3 h2]
  refine ⟨{
    toFun := fun p => sphereDirection (ℓ p) (hℓ p)
    continuous_toFun := ((hℓc.norm.inv₀ fun p => norm_ne_zero_iff.2 (hℓ p)).smul hℓc).subtype_mk _
    map_zero_left := fun b => ?_
    map_one_left := fun b => ?_ }⟩
  · have h0 : ℓ (0, b) = (f b).1 := by simp [ℓ]
    have : ‖ℓ (0, b)‖ = 1 := by rw [h0, norm_eq_of_mem_sphere]
    rw [sphereDirection_of_norm_eq_one _ this]
    exact Subtype.ext h0
  · have h0 : ℓ (1, b) = (g b).1 := by simp [ℓ]
    have : ‖ℓ (1, b)‖ = 1 := by rw [h0, norm_eq_of_mem_sphere]
    rw [sphereDirection_of_norm_eq_one _ this]
    exact Subtype.ext h0

theorem continuous_orthogonalGroup_smul {A : B → orthogonalGroup (Fin (m + 1)) ℝ}
    {f : B → EuclideanSpace ℝ (Fin (m + 1))} (hA : Continuous A) (hf : Continuous f) :
    Continuous fun b => A b • f b := by
  have := continuousSMul_orthogonalGroup_euclideanSpace (m + 1)
  exact hA.smul hf

theorem orthogonalGroup_smul_mem_sphere (A : orthogonalGroup (Fin (m + 1)) ℝ) (y : 𝕊 m) :
    A • y.1 ∈ 𝕊 m := by
  rw [mem_sphere_zero_iff_norm, norm_orthogonalGroup_smul, norm_eq_of_mem_sphere]

/-- The map `b ↦ A(b) f(b)` for `A : B → O(m+1)`. -/
def rotateMap (A : C(B, orthogonalGroup (Fin (m + 1)) ℝ)) (f : C(B, 𝕊 m)) : C(B, 𝕊 m) :=
  ⟨fun b => ⟨A b • (f b).1, orthogonalGroup_smul_mem_sphere (A b) (f b)⟩,
    (continuous_orthogonalGroup_smul A.continuous
      (continuous_subtype_val.comp f.continuous)).subtype_mk _⟩

theorem coe_rotateMap (A : C(B, orthogonalGroup (Fin (m + 1)) ℝ)) (f : C(B, 𝕊 m)) (b : B) :
    (rotateMap A f b).1 = A b • (f b).1 :=
  rfl

theorem rotateMap_homotopic {A₀ A₁ : C(B, orthogonalGroup (Fin (m + 1)) ℝ)}
    (h : A₀.Homotopic A₁) (f : C(B, 𝕊 m)) : (rotateMap A₀ f).Homotopic (rotateMap A₁ f) := by
  obtain ⟨H⟩ := h
  let R := rotateMap H.toContinuousMap (f.comp ⟨Prod.snd, continuous_snd⟩)
  refine ⟨⟨R, fun b => Subtype.ext ?_, fun b => Subtype.ext ?_⟩⟩
  · change H (0, b) • (f b).1 = A₀ b • (f b).1
    rw [H.apply_zero]
  · change H (1, b) • (f b).1 = A₁ b • (f b).1
    rw [H.apply_one]

theorem orthogonalGroup_det (A : orthogonalGroup (Fin (m + 1)) ℝ) :
    A.1.det = 1 ∨ A.1.det = -1 := by
  have h := congrArg Matrix.det (orthogonalGroup_mul_transpose A)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  exact mul_self_eq_one_iff.1 h

/-- For `m` even and `A ∈ O(m + 1)`, the map `A f` is homotopic to `f` or to `-f`: `A` or `-A` is
joined to `1` in `O(m + 1)`. -/
theorem rotateMap_const_homotopic (hm : Even m) (A : orthogonalGroup (Fin (m + 1)) ℝ)
    (f : C(B, 𝕊 m)) : (rotateMap (.const B A) f).Homotopic f ∨
      (rotateMap (.const B A) f).Homotopic (antipodalMap f) := by
  have key : ∀ A' : orthogonalGroup (Fin (m + 1)) ℝ, A.1.det = A'.1.det →
      (rotateMap (.const B A) f).Homotopic (rotateMap (.const B A') f) := fun A' h => by
    obtain ⟨γ⟩ := TauCeti.Matrix.joined_orthogonalGroup_iff_det_eq.2 h
    exact rotateMap_homotopic ⟨⟨⟨fun p => γ p.1, γ.continuous.comp continuous_fst⟩,
      fun _ => γ.source, fun _ => γ.target⟩⟩ f
  rcases orthogonalGroup_det A with h | h
  · refine Or.inl ((key 1 (h.trans Matrix.det_one.symm)).trans ?_)
    have : rotateMap (.const B 1) f = f :=
      ContinuousMap.ext fun b => Subtype.ext (one_smul _ (f b).1)
    rw [this]
  · have hneg : (-1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) ∈ orthogonalGroup (Fin (m + 1)) ℝ := by
      rw [mem_orthogonalGroup_iff, transpose_neg, transpose_one, neg_mul_neg, one_mul]
    refine Or.inr ((key ⟨-1, hneg⟩ (h.trans ?_)).trans ?_)
    · change _ = (-1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).det
      rw [Matrix.det_neg, Matrix.det_one, mul_one, Fintype.card_fin, hm.add_one.neg_one_pow]
    · have : rotateMap (.const B ⟨-1, hneg⟩) f = antipodalMap f :=
        ContinuousMap.ext fun b => Subtype.ext (WithLp.ofLp_injective 2 (by
          rw [coe_rotateMap, ofLp_orthogonalGroup_smul]
          change (-1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *ᵥ (f b).1.ofLp = -(f b).1.ofLp
          rw [Matrix.neg_mulVec, Matrix.one_mulVec]))
      rw [this]

end Homotopies

/-! ### Matrices fixing the frame `J` -/

section Frame

/-- `J = (e₀, …, e_m)`, an `N × (m+1)` matrix. -/
local notation "J" => frameMatrix N (m + 1) (m + 1)

theorem transpose_frame_mul_frame (hN : m + 1 ≤ N) : (J)ᵀ * J = 1 := by
  rw [transpose_frameMatrix_mul hN, ← Matrix.diagonal_one]
  exact congrArg _ (funext fun c => ite_eq_left c.2)

/-- `F Fᵀ` is the diagonal matrix with `l` ones, for `F = (e₀, …, e_{l-1}, 0, …, 0)`. -/
theorem frameMatrix_mul_transpose {r l : ℕ} (hl : l ≤ r) :
    frameMatrix N r l * (frameMatrix N r l)ᵀ =
      Matrix.diagonal fun i : Fin N => if (i : ℕ) < l then 1 else 0 := by
  ext i j
  rw [Matrix.mul_apply, diagonal_apply]
  by_cases hi : (i : ℕ) < l
  · rw [Finset.sum_eq_single ⟨i, hi.trans_le hl⟩]
    · rw [transpose_apply, frameMatrix_apply, frameMatrix_apply]
      by_cases hij : i = j
      · subst hij
        simp [hi]
      · have : ¬ (j : ℕ) = i := fun h => hij (Fin.ext h.symm)
        simp [hij, this]
    · intro c _ hc
      rw [frameMatrix_apply, ite_eq_right fun h => hc (Fin.ext h.1.symm), zero_mul]
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [hi]
    · intro c _
      rw [frameMatrix_apply, ite_eq_right fun h => hi (h.1.trans_lt h.2), zero_mul]

/-- The matrix `diag(1, …, 1, -1, …, -1)` with `l` ones. -/
def frameSign (N l : ℕ) : orthogonalGroup (Fin N) ℝ :=
  ⟨Matrix.diagonal fun i : Fin N => if (i : ℕ) < l then 1 else -1, by
    rw [mem_orthogonalGroup_iff, diagonal_transpose, diagonal_mul_diagonal, ← Matrix.diagonal_one]
    refine congrArg _ (funext fun i => ?_)
    by_cases hi : (i : ℕ) < l <;> simp [hi]⟩

theorem frameSign_mem (N l : ℕ) : frameSign N l ∈ orthogonalStabilizer N l := by
  refine mem_orthogonalStabilizer_iff.2 fun i j hj => ?_
  change Matrix.diagonal _ i j = _
  rw [diagonal_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp [hj]
  · simp [hij]

theorem one_add_frameSign {r l : ℕ} (hl : l ≤ r) :
    (1 : Matrix (Fin N) (Fin N) ℝ) + (frameSign N l).1 =
      (2 : ℝ) • (frameMatrix N r l * (frameMatrix N r l)ᵀ) := by
  rw [frameMatrix_mul_transpose hl]
  change 1 + Matrix.diagonal _ = _
  rw [← Matrix.diagonal_one, Matrix.diagonal_add, ← Matrix.diagonal_smul]
  refine congrArg _ (funext fun i => ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  split_ifs <;> norm_num

/-- A matrix `M` with `diag(1, …, 1, -1, …, -1) M = M`, `l` ones, has `F Fᵀ M = M`. -/
theorem frame_mul_transpose_mul_eq {r l : ℕ} (hl : l ≤ r) {ι : Type*} {M : Matrix (Fin N) ι ℝ}
    (h : (frameSign N l).1 * M = M) : frameMatrix N r l * ((frameMatrix N r l)ᵀ * M) = M := by
  have h1 := congrArg (· * M) (one_add_frameSign (N := N) hl)
  simp only [Matrix.add_mul, Matrix.one_mul, h, Matrix.smul_mul] at h1
  rw [← two_smul ℝ M] at h1
  rw [← Matrix.mul_assoc]
  exact (smul_right_injective _ (two_ne_zero (α := ℝ)) h1).symm

theorem frameSign_mul_frame (hN : m + 1 ≤ N) : (frameSign N (m + 1)).1 * J = J :=
  (mul_frameMatrix_eq_iff hN le_rfl).2 (frameSign_mem N (m + 1))

/-- The reflection `1 - 2 (Ju)(Ju)ᵀ` of `ℝ^N` for a unit vector `u ∈ ℝ^{m+1}`. -/
def frameReflection (hN : m + 1 ≤ N) (u : EuclideanSpace ℝ (Fin (m + 1))) (hu : ‖u‖ = 1) :
    orthogonalGroup (Fin N) ℝ :=
  ⟨1 - (2 : ℝ) • (J * outer u * (J)ᵀ), by
    have hu2 : outer u * outer u = outer u := by rw [outer_mul_outer, hu, one_pow, one_smul]
    have hT : (J * outer u * (J)ᵀ)ᵀ = J * outer u * (J)ᵀ := by
      rw [transpose_mul, transpose_mul, transpose_transpose, transpose_outer, Matrix.mul_assoc]
    have h2 : (J * outer u * (J)ᵀ) * (J * outer u * (J)ᵀ) = J * outer u * (J)ᵀ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (J)ᵀ, transpose_frame_mul_frame hN, Matrix.one_mul,
        ← Matrix.mul_assoc (outer u), hu2]
    rw [mem_orthogonalGroup_iff]
    rw [transpose_sub, transpose_one, transpose_smul, hT, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, h2]
    module⟩

theorem frameReflection_mul (hN : m + 1 ≤ N) {u : EuclideanSpace ℝ (Fin (m + 1))} (hu : ‖u‖ = 1)
    {ι : Type*} (M : Matrix (Fin N) ι ℝ) :
    (frameReflection hN u hu).1 * M = M - (2 : ℝ) • (J * (outer u * ((J)ᵀ * M))) := by
  change (1 - (2 : ℝ) • (J * outer u * (J)ᵀ)) * M = _
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc]

end Frame

theorem trace_outer_mul_outer (u w : EuclideanSpace ℝ (Fin (m + 1))) :
    (outer u * outer w).trace = inner ℝ u w ^ 2 := by
  rw [outer, outer, vecMulVec_mul_vecMulVec, vecMulVec_smul, trace_smul, trace_vecMulVec,
    pow_two, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct_comm w.ofLp]

theorem trace_outer (u : EuclideanSpace ℝ (Fin (m + 1))) : (outer u).trace = ‖u‖ ^ 2 := by
  rw [outer, trace_vecMulVec, dotProduct_self_eq_norm_sq]

/-! ### The invariance -/

section Invariance

variable (hN : m + 1 ≤ N) {φ ψ : C(𝕊 k, 𝕊 m)}
  (θ : EquivariantHomeomorph (orthogonalGroup (Fin N) ℝ) (DefectSpace N (sphereConeMap φ))
    (DefectSpace N (sphereConeMap ψ)))
  (hθ : ∀ p, (θ p).base = p.base)

/-- The point `θ(x, J A(v_φ(x)))` of `X_ψ`. -/
def sectImage (x : 𝔻 k) : DefectSpace N (sphereConeMap ψ) :=
  θ (DefectSpace.sect hN (norm_sphereConeMap_le φ) x)

/-- The matrix `L(x)` with `θ(x, J A(v_φ(x))) = (x, J L(x))`. -/
def sectMatrix (x : 𝔻 k) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  (frameMatrix N (m + 1) (m + 1))ᵀ * (sectImage hN θ x).mat

theorem continuous_sectMatrix : Continuous (sectMatrix hN θ) :=
  continuous_const.matrix_mul (DefectSpace.continuous_mat.comp
    (θ.continuous.comp (ContinuousMap.continuous _)))

/-- `J L(x)` is the matrix of `θ(x, J A(v_φ(x)))`: that point is fixed by
`diag(1, …, 1, -1, …, -1)`. -/
theorem frame_mul_sectMatrix (x : 𝔻 k) :
    frameMatrix N (m + 1) (m + 1) * sectMatrix hN θ x = (sectImage hN θ x).mat := by
  refine frame_mul_transpose_mul_eq le_rfl ?_
  have h : frameSign N (m + 1) • DefectSpace.sect hN (norm_sphereConeMap_le φ) x =
      DefectSpace.sect hN (norm_sphereConeMap_le φ) x := by
    refine DefectSpace.ext rfl ?_
    rw [DefectSpace.mat_smul, DefectSpace.mat_sect, ← Matrix.mul_assoc, frameSign_mul_frame hN]
  rw [← DefectSpace.mat_smul, sectImage, ← θ.map_smul, h]

include hθ in
/-- `L(x)ᵀ L(x) = 1 - v_ψ(x) v_ψ(x)ᵀ`. -/
theorem transpose_sectMatrix_mul (x : 𝔻 k) :
    (sectMatrix hN θ x)ᵀ * sectMatrix hN θ x = 1 - outer (sphereConeMap ψ x) := by
  have h : (sectImage hN θ x).base = x := hθ _
  rw [← h, ← (sectImage hN θ x).transpose_mat_mul, h, ← frame_mul_sectMatrix hN θ x,
    transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (frameMatrix N (m + 1) (m + 1))ᵀ,
    transpose_frame_mul_frame hN, Matrix.one_mul]

/-- For `|b| = 1`: `φ(b) φ(b)ᵀ L(b) = 0`, as `(b, J A(φ(b)))` is fixed by the reflection in the
hyperplane orthogonal to `J φ(b)`. -/
theorem outer_mul_sectMatrix (b : 𝕊 k) : outer (φ b).1 * sectMatrix hN θ (polar 1 b) = 0 := by
  have hφ := norm_eq_of_mem_sphere (φ b)
  have hv : sphereConeMap φ (polar 1 b) = (φ b).1 := by
    rw [sphereConeMap_polar]
    exact one_smul _ _
  have h0 : outer (φ b).1 * defectRoot (φ b).1 = 0 := by
    rw [defectRoot, rootCoeff, hφ, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul,
      outer_mul_outer, hφ]
    norm_num
  have h1 : frameReflection hN (φ b).1 hφ •
        DefectSpace.sect hN (norm_sphereConeMap_le φ) (polar 1 b) =
      DefectSpace.sect hN (norm_sphereConeMap_le φ) (polar 1 b) := by
    refine DefectSpace.ext rfl ?_
    rw [DefectSpace.mat_smul, DefectSpace.mat_sect, frameReflection_mul, ← Matrix.mul_assoc _ᵀ,
      transpose_frame_mul_frame hN, Matrix.one_mul, hv, h0, Matrix.mul_zero, smul_zero, sub_zero]
  have h2 : (frameReflection hN (φ b).1 hφ).1 * (sectImage hN θ (polar 1 b)).mat =
      (sectImage hN θ (polar 1 b)).mat := by
    rw [← DefectSpace.mat_smul, sectImage, ← θ.map_smul, h1]
  rw [frameReflection_mul, sub_eq_self, smul_eq_zero_iff_right two_ne_zero] at h2
  have h3 := congrArg ((frameMatrix N (m + 1) (m + 1))ᵀ * ·) h2
  simp only [Matrix.mul_zero] at h3
  rwa [← Matrix.mul_assoc, transpose_frame_mul_frame hN, Matrix.one_mul] at h3

/-- The matrix `B(x) = L(x) A(v_ψ(x))⁻¹`. -/
def transitionMatrix (x : 𝔻 k) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  sectMatrix hN θ x * (defectRoot (sphereConeMap ψ x))⁻¹

theorem isUnit_det_defectRoot_sphereConeMap (ψ : C(𝕊 k, 𝕊 m)) {x : 𝔻 k} (hx : ‖x.1‖ < 1) :
    IsUnit (defectRoot (sphereConeMap ψ x)).det :=
  (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_defectRoot ((norm_sphereConeMap ψ x).trans_lt hx))

theorem transitionMatrix_mul {x : 𝔻 k} (hx : ‖x.1‖ < 1) :
    transitionMatrix hN θ x * defectRoot (sphereConeMap ψ x) = sectMatrix hN θ x := by
  rw [transitionMatrix, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_det_defectRoot_sphereConeMap ψ hx), Matrix.mul_one]

include hθ in
theorem transitionMatrix_mem {x : 𝔻 k} (hx : ‖x.1‖ < 1) :
    transitionMatrix hN θ x ∈ orthogonalGroup (Fin (m + 1)) ℝ := by
  have hu := isUnit_det_defectRoot_sphereConeMap ψ hx
  rw [mem_orthogonalGroup_iff', transitionMatrix, transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc _ _ (_)⁻¹, transpose_sectMatrix_mul hN θ hθ,
    ← defectRoot_mul_self (norm_sphereConeMap_le ψ x),
    Matrix.mul_assoc (defectRoot _), Matrix.mul_nonsing_inv _ hu, Matrix.mul_one,
    transpose_nonsing_inv, transpose_defectRoot, Matrix.nonsing_inv_mul _ hu]

theorem continuousOn_transitionMatrix :
    ContinuousOn (transitionMatrix hN θ) {x | ‖x.1‖ < 1} := by
  have hA : Continuous fun x : 𝔻 k => defectRoot (sphereConeMap ψ x) :=
    continuous_defectRoot.comp (sphereConeMap ψ).continuous
  have : transitionMatrix hN θ = fun x => sectMatrix hN θ x *
      ((defectRoot (sphereConeMap ψ x)).det⁻¹ • (defectRoot (sphereConeMap ψ x)).adjugate) := by
    funext x
    rw [transitionMatrix, Matrix.inv_def, Ring.inverse_eq_inv']
  rw [this]
  have h : ContinuousOn (fun x : 𝔻 k => (defectRoot (sphereConeMap ψ x)).det⁻¹ •
      (defectRoot (sphereConeMap ψ x)).adjugate) {x | ‖x.1‖ < 1} := by
    refine (hA.matrix_det.continuousOn.inv₀ fun x hx => ?_).smul hA.matrix_adjugate.continuousOn
    exact (isUnit_det_defectRoot_sphereConeMap ψ hx).ne_zero
  rw [continuousOn_iff_continuous_domRestrict] at h ⊢
  exact ((continuous_sectMatrix hN θ).comp continuous_subtype_val).matrix_mul h

include hθ in
/-- **`⟨φ(b), B(tb) ψ(b)⟩² t² = 1 - tr(φ(b) φ(b)ᵀ L(tb) L(tb)ᵀ)`** for `t < 1`. -/
theorem inner_transitionMatrix (t : I) (b : 𝕊 k)
    (hx : ‖(polar t b).1‖ < 1) :
    (t : ℝ) ^ 2 * inner ℝ (φ b).1 ((⟨transitionMatrix hN θ (polar t b),
        transitionMatrix_mem hN θ hθ hx⟩ : orthogonalGroup (Fin (m + 1)) ℝ) • (ψ b).1) ^ 2 =
      1 - (outer (φ b).1 * (sectMatrix hN θ (polar t b) *
        (sectMatrix hN θ (polar t b))ᵀ)).trace := by
  set g : orthogonalGroup (Fin (m + 1)) ℝ :=
    ⟨transitionMatrix hN θ (polar t b), transitionMatrix_mem hN θ hθ hx⟩ with hg
  have h1 : sectMatrix hN θ (polar t b) = g.1 * defectRoot (sphereConeMap ψ (polar t b)) :=
    (transitionMatrix_mul hN θ hx).symm
  have h2 : outer ((t : ℝ) • (ψ b).1) = (t : ℝ) ^ 2 • outer (ψ b).1 := by
    ext i j
    rw [outer_apply, Matrix.smul_apply, outer_apply, PiLp.smul_apply, PiLp.smul_apply]
    simp only [smul_eq_mul]
    ring
  rw [h1, transpose_mul, transpose_defectRoot, Matrix.mul_assoc g.1, ← Matrix.mul_assoc _ _ g.1ᵀ,
    defectRoot_mul_self (norm_sphereConeMap_le ψ _), sphereConeMap_polar, h2, Matrix.sub_mul,
    Matrix.one_mul, Matrix.mul_sub, orthogonalGroup_mul_transpose, Matrix.mul_sub, Matrix.mul_one,
    trace_sub,
    trace_outer, norm_eq_of_mem_sphere, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
    trace_smul, ← Matrix.mul_assoc g.1, mul_outer_mul_transpose, trace_outer_mul_outer]
  rw [smul_eq_mul]
  ring

include hN hθ in
theorem homotopic_or_of_equivariantHomeomorph (hm : Even m) (hk : 1 ≤ k) :
    φ.Homotopic ψ ∨ (antipodalMap φ).Homotopic ψ := by
  -- a radius `t₀` near `1`
  let R : I × (𝕊 k) → ℝ := fun p => (outer (φ p.2).1 * (sectMatrix hN θ (polar p.1 p.2) *
    (sectMatrix hN θ (polar p.1 p.2))ᵀ)).trace
  have hLc := (continuous_sectMatrix hN θ).comp (continuous_polar (k := k))
  have hR : Continuous R := ((continuous_outer.comp (continuous_subtype_val.comp
    (φ.continuous.comp continuous_snd))).matrix_mul
      (hLc.matrix_mul hLc.matrix_transpose)).matrix_trace
  have hR1 : ∀ b, R (1, b) < 1 := fun b => by
    simp only [R]
    rw [← Matrix.mul_assoc, outer_mul_sectMatrix, Matrix.zero_mul, trace_zero]
    exact zero_lt_one
  have hev : ∀ᶠ t : I in 𝓝 1, ∀ b, R (t, b) < 1 := by
    have := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : I))
      (K := (univ : Set (𝕊 k))) (P := fun t b => R (t, b) < 1) fun b _ =>
        (hR.tendsto (1, b)).eventually_lt_const (hR1 b)
    simpa using this
  have : (𝓝[<] (1 : I)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
  have hev' : ∀ᶠ t : I in 𝓝[<] 1, ((∀ b, R (t, b) < 1) ∧ 0 < t) ∧ t < 1 :=
    ((hev.and (lt_mem_nhds zero_lt_one)).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨t₀, ⟨ht₀, h0t⟩, ht1⟩ := hev'.exists
  have h0t' : (0 : ℝ) < t₀ := h0t
  have ht1' : (t₀ : ℝ) < 1 := ht1
  -- the homotopy `B(s t₀ b) ψ(b)`
  have hlt : ∀ (s : I) b, ‖(polar (s * t₀) b : 𝔻 k).1‖ < 1 := fun s b => by
    rw [norm_polar]
    exact (mul_le_of_le_one_left h0t'.le s.2.2).trans_lt ht1'
  let A : C(I × (𝕊 k), orthogonalGroup (Fin (m + 1)) ℝ) :=
    ⟨fun p => ⟨transitionMatrix hN θ (polar (p.1 * t₀) p.2),
        transitionMatrix_mem hN θ hθ (hlt p.1 p.2)⟩,
      ((continuousOn_transitionMatrix hN θ).comp_continuous
        (continuous_polar.comp ((continuous_fst.mul continuous_const).prodMk continuous_snd))
          fun p => hlt p.1 p.2).subtype_mk _⟩
  let A₁ : C(𝕊 k, orthogonalGroup (Fin (m + 1)) ℝ) :=
    ⟨fun b => A (1, b), A.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hA₀ : ∀ b b' : 𝕊 k, A (0, b) = A (0, b') := fun b b' => by
    have : (polar (0 * t₀) b : 𝔻 k) = polar (0 * t₀) b' := by
      apply Subtype.ext
      rw [coe_polar, coe_polar, zero_mul]
      simp
    exact Subtype.ext (congrArg (transitionMatrix hN θ) this)
  obtain ⟨b₀⟩ : Nonempty (𝕊 k) := (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
  have hhom : (ContinuousMap.const (𝕊 k) (A (0, b₀))).Homotopic A₁ :=
    ⟨⟨A, fun b => hA₀ b b₀, fun b => rfl⟩⟩
  have h₁ : (rotateMap A₁ ψ).Homotopic ψ ∨ (rotateMap A₁ ψ).Homotopic (antipodalMap ψ) := by
    have h := (rotateMap_homotopic hhom ψ).symm
    exact (rotateMap_const_homotopic hm (A (0, b₀)) ψ).imp h.trans h.trans
  -- the sign of `⟨φ(b), B(t₀ b) ψ(b)⟩`
  let f : (𝕊 k) → ℝ := fun b => inner ℝ (φ b).1 (rotateMap A₁ ψ b).1
  have hf : Continuous f := (continuous_subtype_val.comp φ.continuous).inner
    (continuous_subtype_val.comp (rotateMap A₁ ψ).continuous)
  have hf0 : ∀ b, f b ≠ 0 := fun b hb => by
    have h := inner_transitionMatrix hN θ hθ (1 * t₀) b (hlt 1 b)
    have h' : inner ℝ (φ b).1 ((⟨transitionMatrix hN θ (polar (1 * t₀) b),
        transitionMatrix_mem hN θ hθ (hlt 1 b)⟩ : orthogonalGroup (Fin (m + 1)) ℝ) • (ψ b).1) =
          (0 : ℝ) := hb
    rw [h', one_mul] at h
    have := ht₀ b
    simp only [R] at this
    norm_num at h
    linarith
  have hconn : PreconnectedSpace (𝕊 k) := by
    refine Subtype.preconnectedSpace (isPreconnected_sphere ?_ _ _)
    rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin (k + 1)) ℝ).toBasis, Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_of_le hk
  have hsign : (∀ b, 0 < f b) ∨ ∀ b, f b < 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨b, hb⟩, b', hb'⟩ := hcon
    obtain ⟨c, hc⟩ := mem_range_of_exists_le_of_exists_ge hf ⟨b, hb⟩ ⟨b', hb'⟩
    exact hf0 c hc
  rcases hsign with h | h
  · have h2 : φ.Homotopic (rotateMap A₁ ψ) := homotopic_of_inner_pos h
    rcases h₁ with h1 | h1
    · exact Or.inl (h2.trans h1)
    · have := Homotopic.antipodalMap (h2.trans h1)
      rw [antipodalMap_antipodalMap] at this
      exact Or.inr this
  · have h2 : (antipodalMap φ).Homotopic (rotateMap A₁ ψ) := homotopic_of_inner_pos fun b => by
      rw [antipodalMap_apply]
      change 0 < inner ℝ (-(φ b).1) _
      rw [inner_neg_left]
      exact neg_pos.2 (h b)
    rcases h₁ with h1 | h1
    · exact Or.inr (h2.trans h1)
    · have := Homotopic.antipodalMap (h2.trans h1)
      rw [antipodalMap_antipodalMap, antipodalMap_antipodalMap] at this
      exact Or.inl this

end Invariance

/-- **`±[φ]` is an invariant of `X_φ`**: for `m` even and `k ≥ 1`, if the `O(N)`-spaces `X_φ` and
`X_ψ` over `D^{k+1}` are equivalent over `D^{k+1}`, then `φ` or `-φ` is homotopic to `ψ`. -/
theorem homotopic_or_of_coneSpaceOver_equivalent (hm : Even m) (hk : 1 ≤ k) (hN : m + 1 ≤ N)
    {φ ψ : C(𝕊 k, 𝕊 m)} (h : (coneSpaceOver hN φ).Equivalent (coneSpaceOver hN ψ)) :
    φ.Homotopic ψ ∨ (antipodalMap φ).Homotopic ψ := by
  obtain ⟨θ, hθ⟩ := h
  exact homotopic_or_of_equivariantHomeomorph hN θ hθ hm hk

/-- **`X_φ ≅ X_ψ` over `D^{k+1}` exactly when `φ ≃ ψ` or `-φ ≃ ψ`**, for `m` even and `k ≥ 1`. -/
theorem coneSpaceOver_equivalent_iff (hm : Even m) (hk : 1 ≤ k) (hN : m + 1 ≤ N)
    {φ ψ : C(𝕊 k, 𝕊 m)} : (coneSpaceOver hN φ).Equivalent (coneSpaceOver hN ψ) ↔
      φ.Homotopic ψ ∨ (antipodalMap φ).Homotopic ψ := by
  refine ⟨homotopic_or_of_coneSpaceOver_equivalent hm hk hN, ?_⟩
  rintro (h | h)
  · exact coneSpaceOver_equivalent_of_homotopic hN h
  · exact (coneSpaceOver_equivalent_antipodalMap hN φ).symm.trans
      (coneSpaceOver_equivalent_of_homotopic hN h)

end TopComb
