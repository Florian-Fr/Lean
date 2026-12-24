module

public import TopComb.TransformationGroups.LensSpaceBrieskornOrbit
public import TopComb.TransformationGroups.TwistedProduct
public import TopComb.TransformationGroups.SigmaSpaceBrieskorn

/-!
# `W_0^{2n-1} ≅ O(n) ×_{O(n-1)} Sⁿ`

Exercise V.4 (first part) of G. E. Bredon, *Introduction to Compact Transformation Groups*
(Academic Press, 1972), p. 294. The `O(n)`-space `W_0^{2n-1}` is the set of points
`(z₀, z) ∈ ℂ × ℂⁿ` with `1 + z₁² + ⋯ + zₙ² = 0` and `|z₀|² + ‖z‖² = 2`
(`TopComb.OrthBrieskorn n 0 2`). Write `z = x + i y`.

* `TopComb.orthBrieskornZeroRetraction`: `(z₀, x, y) ↦ (1, 0, y/‖y‖)` is an equivariant
  retraction of `W_0^{2n-1}` onto the orbit of `(1, 0, e₀)`
  (`TopComb.isRetraction_orthBrieskornZero`).
* `TopComb.nonempty_equivariantHomeomorph_orthBrieskornZero`: `W_0^{2n-1} ≅ O(n) ×_{O(n-1)} Sⁿ` as
  `O(n)`-spaces. Here `O(n - 1)` is the isotropy group `O(n)_{e₀}` (a matrix fixing `e₀` is
  `1 ⊕ B` with `B ∈ O(n - 1)`, `TopComb.stabilizerSphereMulEquiv`), and
  `Sⁿ = {(c, v) ∈ ℂ × ℝⁿ⁻¹ | |c|² + ‖v‖² = 1}` (`TopComb.ComplexProdSphere`) with `1 ⊕ B` acting
  by `(c, v) ↦ (c, B v)`: the action of `O(n - 1) ⊆ O(n + 1)` on `Sⁿ ⊆ ℝ² × ℝⁿ⁻¹`.

In the coordinates `(z₀, x, y)` of `TopComb.WZero n` (`TopComb.orthBrieskornZeroWZero`) these are
`TopComb.wZeroRetraction`, `TopComb.isRetraction_wZero` and
`TopComb.nonempty_equivariantHomeomorph_wZero`.

The proof presents `W_0^{2n-1}` as `O(n) ×_{O(n)_{e₀}} F` for the fibre `F` of the equivariant
map `(z₀, x, y) ↦ y/‖y‖` to `Sⁿ⁻¹ = O(n)/O(n)_{e₀}` (Proposition II.3.2), and identifies `F`, the
points with `y = ‖y‖ e₀` (so that `x ⊥ e₀` and `|z₀|² + 2‖x‖² = 1`), with `Sⁿ` by
`(z₀, x, y) ↦ (z₀, √2 x)`.
-/

@[expose] public section

noncomputable section

open Set Function Metric MulAction Complex Matrix

open scoped RealInnerProductSpace

namespace TopComb

variable {m : ℕ}

/-! ### Real and imaginary parts on `W_0` -/

theorem orthogonalGroup_smul_zero {n : ℕ} (A : orthogonalGroup (Fin n) ℝ) :
    A • (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  have h := orthogonalGroup_smul_real_smul A 0 0
  rwa [zero_smul, zero_smul] at h

theorem norm_sq_eq_reVec_imVec {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) :
    ‖z‖ ^ 2 = ‖reVec z‖ ^ 2 + ‖imVec z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, sum_norm_sq_eq]

theorem sum_sq_eq_reVec_imVec {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) :
    ∑ j, z j ^ 2 =
      ((‖reVec z‖ ^ 2 - ‖imVec z‖ ^ 2 : ℝ) : ℂ) + ((2 * ⟪reVec z, imVec z⟫ : ℝ) : ℂ) * I :=
  congrArg Prod.snd (orthInvariant_eq z)

/-- `(z₀, x + i y) ∈ W_0^{2n-1}`: `‖y‖² = 1 + ‖x‖²`, `x ⊥ y` and `|z₀|² + ‖x‖² + ‖y‖² = 2`. -/
theorem mem_orthBrieskornSet_zero_iff {n : ℕ} {z₀ : ℂ} {z : EuclideanSpace ℂ (Fin n)} :
    (z₀, z) ∈ orthBrieskornSet n 0 2 ↔
      ‖imVec z‖ ^ 2 = 1 + ‖reVec z‖ ^ 2 ∧ ⟪reVec z, imVec z⟫ = 0 ∧
        ‖z₀‖ ^ 2 + ‖reVec z‖ ^ 2 + ‖imVec z‖ ^ 2 = 2 := by
  change ‖z₀‖ ^ 2 + ‖z‖ ^ 2 = 2 ∧ z₀ ^ 0 + ∑ j, z j ^ 2 = 0 ↔ _
  rw [norm_sq_eq_reVec_imVec, sum_sq_eq_reVec_imVec, pow_zero, Complex.ext_iff]
  simp only [add_re, one_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero, zero_re, add_im, one_im, mul_im, zero_add, zero_im]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨by linarith, ⟨by linarith, by rw [h₂]; ring⟩⟩

namespace OrthBrieskorn

variable {n : ℕ} (w : OrthBrieskorn n 0 2)

theorem norm_imVec_sq : ‖imVec w.1.2‖ ^ 2 = 1 + ‖reVec w.1.2‖ ^ 2 :=
  (mem_orthBrieskornSet_zero_iff.1 w.2).1

theorem inner_reVec_imVec : ⟪reVec w.1.2, imVec w.1.2⟫ = 0 :=
  (mem_orthBrieskornSet_zero_iff.1 w.2).2.1

theorem norm_sq_add_reVec_imVec : ‖w.1.1‖ ^ 2 + ‖reVec w.1.2‖ ^ 2 + ‖imVec w.1.2‖ ^ 2 = 2 :=
  (mem_orthBrieskornSet_zero_iff.1 w.2).2.2

theorem imVec_ne_zero : imVec w.1.2 ≠ 0 := by
  intro h
  have := w.norm_imVec_sq
  rw [h, norm_zero] at this
  nlinarith [norm_nonneg (reVec w.1.2)]

theorem norm_imVec_pos : 0 < ‖imVec w.1.2‖ := norm_pos_iff.2 w.imVec_ne_zero

theorem imVec_smul (A : orthogonalGroup (Fin n) ℝ) : imVec (A • w).1.2 = A • imVec w.1.2 :=
  imVec_orthSmul A _

theorem reVec_smul (A : orthogonalGroup (Fin n) ℝ) : reVec (A • w).1.2 = A • reVec w.1.2 :=
  reVec_orthSmul A _

end OrthBrieskorn

/-! ### The retraction -/

/-- The direction `y/‖y‖ ∈ Sⁿ⁻¹` of the imaginary part of a point of `W_0^{2n-1}`. -/
def orthBrieskornZeroDir (w : OrthBrieskorn (m + 1) 0 2) :
    sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
  ⟨‖imVec w.1.2‖⁻¹ • imVec w.1.2, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ w.norm_imVec_pos.ne']⟩

theorem continuous_orthBrieskornZeroDir :
    Continuous (orthBrieskornZeroDir (m := m)) := by
  have hy : Continuous fun w : OrthBrieskorn (m + 1) 0 2 => imVec w.1.2 :=
    continuous_imVec.comp (continuous_snd.comp continuous_subtype_val)
  exact ((hy.norm.inv₀ fun w => w.norm_imVec_pos.ne').smul hy).subtype_mk _

theorem coe_orthBrieskornZeroDir_smul (A : orthogonalGroup (Fin (m + 1)) ℝ)
    (w : OrthBrieskorn (m + 1) 0 2) :
    (orthBrieskornZeroDir (A • w) : EuclideanSpace ℝ (Fin (m + 1))) =
      A • (orthBrieskornZeroDir w : EuclideanSpace ℝ (Fin (m + 1))) := by
  simp only [orthBrieskornZeroDir, OrthBrieskorn.imVec_smul, norm_orthogonalGroup_smul,
    orthogonalGroup_smul_real_smul]

/-- The point `(1, 0, u)` of `W_0^{2n-1}` for a unit vector `u`. -/
def orthBrieskornZeroPoint (u : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    OrthBrieskorn (m + 1) 0 2 :=
  ⟨(1, ofReIm 0 u), by
    have hu : ‖(u : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 := mem_sphere_zero_iff_norm.1 u.2
    rw [mem_orthBrieskornSet_zero_iff, reVec_ofReIm, imVec_ofReIm, hu, norm_zero, inner_zero_left]
    norm_num⟩

/-- The action of `O(n)` on `Sⁿ⁻¹`. -/
def sphereSmul (A : orthogonalGroup (Fin (m + 1)) ℝ)
    (u : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
  ⟨A • (u : EuclideanSpace ℝ (Fin (m + 1))), by
    rw [mem_sphere_zero_iff_norm, norm_orthogonalGroup_smul]
    exact mem_sphere_zero_iff_norm.1 u.2⟩

theorem orthBrieskornZeroPoint_smul (A : orthogonalGroup (Fin (m + 1)) ℝ)
    (u : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    A • orthBrieskornZeroPoint u = orthBrieskornZeroPoint (sphereSmul A u) := by
  refine Subtype.ext (Prod.ext rfl ?_)
  change orthSmul A (ofReIm 0 u) = ofReIm 0 (A • (u : EuclideanSpace ℝ (Fin (m + 1))))
  rw [orthSmul, reVec_ofReIm, imVec_ofReIm, orthogonalGroup_smul_zero]

theorem orthBrieskornZeroDir_point (u : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    orthBrieskornZeroDir (orthBrieskornZeroPoint u) = u := by
  refine Subtype.ext ?_
  change ‖imVec (ofReIm 0 (u : EuclideanSpace ℝ (Fin (m + 1))))‖⁻¹ •
    imVec (ofReIm 0 (u : EuclideanSpace ℝ (Fin (m + 1)))) = u
  rw [imVec_ofReIm, mem_sphere_zero_iff_norm.1 u.2, inv_one, one_smul]

/-- **The retraction `(z₀, x, y) ↦ (1, 0, y/‖y‖)`** of `W_0^{2n-1}` (Bredon, Exercise V.4). -/
def orthBrieskornZeroRetraction (w : OrthBrieskorn (m + 1) 0 2) : OrthBrieskorn (m + 1) 0 2 :=
  orthBrieskornZeroPoint (orthBrieskornZeroDir w)

/-- The base point `(1, 0, e₀)` of `W_0^{2n-1}`. -/
def orthBrieskornZeroBase (m : ℕ) : OrthBrieskorn (m + 1) 0 2 :=
  orthBrieskornZeroPoint ⟨sphereBasePoint m, by simp⟩

theorem coe_orthBrieskornZeroRetraction (w : OrthBrieskorn (m + 1) 0 2) :
    (orthBrieskornZeroRetraction w : ℂ × EuclideanSpace ℂ (Fin (m + 1))) =
      (1, ofReIm 0 (‖imVec w.1.2‖⁻¹ • imVec w.1.2)) :=
  rfl

/-- **`(z₀, x, y) ↦ (1, 0, y/‖y‖)` is an equivariant retraction of `W_0^{2n-1}` onto the orbit
of `(1, 0, e₀)`**: it is continuous, equivariant and idempotent, with image the orbit. -/
theorem isRetraction_orthBrieskornZero :
    Continuous (orthBrieskornZeroRetraction (m := m)) ∧
      (∀ (A : orthogonalGroup (Fin (m + 1)) ℝ) (w : OrthBrieskorn (m + 1) 0 2),
        orthBrieskornZeroRetraction (A • w) = A • orthBrieskornZeroRetraction w) ∧
      (∀ w : OrthBrieskorn (m + 1) 0 2,
        orthBrieskornZeroRetraction (orthBrieskornZeroRetraction w) =
        orthBrieskornZeroRetraction w) ∧
      range (orthBrieskornZeroRetraction (m := m)) =
        orbit (orthogonalGroup (Fin (m + 1)) ℝ) (orthBrieskornZeroBase m) := by
  have hsmul : ∀ (A : orthogonalGroup (Fin (m + 1)) ℝ) (w : OrthBrieskorn (m + 1) 0 2),
      orthBrieskornZeroRetraction (A • w) = A • orthBrieskornZeroRetraction w := by
    intro A w
    rw [orthBrieskornZeroRetraction, orthBrieskornZeroRetraction, orthBrieskornZeroPoint_smul]
    congr 1
    exact Subtype.ext (coe_orthBrieskornZeroDir_smul A w)
  have hidem : ∀ w : OrthBrieskorn (m + 1) 0 2,
      orthBrieskornZeroRetraction (orthBrieskornZeroRetraction w) =
      orthBrieskornZeroRetraction w := fun w => by
    rw [orthBrieskornZeroRetraction, orthBrieskornZeroRetraction, orthBrieskornZeroDir_point]
  refine ⟨?_, hsmul, hidem, ?_⟩
  · refine (Continuous.subtype_mk (continuous_const.prodMk ?_) _)
    exact continuous_ofReIm.comp (continuous_const.prodMk
      (continuous_subtype_val.comp continuous_orthBrieskornZeroDir))
  · ext w
    constructor
    · rintro ⟨w, rfl⟩
      have hu : (orthBrieskornZeroDir w : EuclideanSpace ℝ (Fin (m + 1))) ∈
          orbit (orthogonalGroup (Fin (m + 1)) ℝ) (sphereBasePoint m) := by
        rw [orbit_single_zero_eq_sphere]
        exact (orthBrieskornZeroDir w).2
      obtain ⟨A, hA⟩ := hu
      have hA : A • sphereBasePoint m = orthBrieskornZeroDir w := hA
      refine ⟨A, ?_⟩
      show A • orthBrieskornZeroBase m = _
      rw [orthBrieskornZeroBase, orthBrieskornZeroPoint_smul, orthBrieskornZeroRetraction]
      congr 1
      exact Subtype.ext hA
    · rintro ⟨A, rfl⟩
      refine ⟨A • orthBrieskornZeroBase m, ?_⟩
      rw [hsmul, orthBrieskornZeroBase, orthBrieskornZeroRetraction, orthBrieskornZeroDir_point]

/-! ### The sphere `Sⁿ ⊆ ℂ × ℝⁿ⁻¹` -/

variable (m) in
/-- The unit sphere `{(c, v) ∈ ℂ × ℝᵐ | |c|² + ‖v‖² = 1}`. -/
def complexProdSphereSet : Set (ℂ × EuclideanSpace ℝ (Fin m)) :=
  {p | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}

variable (m) in
/-- **The sphere `Sᵐ⁺¹ ⊆ ℂ × ℝᵐ = ℝᵐ⁺²`**, with `O(m)` acting on `ℝᵐ`. -/
abbrev ComplexProdSphere : Type := ↥(complexProdSphereSet m)

instance : MulAction (orthogonalGroup (Fin m) ℝ) (ComplexProdSphere m) where
  smul B p := ⟨(p.1.1, B • p.1.2), by
    change _ + _ = _
    rw [norm_orthogonalGroup_smul]
    exact p.2⟩
  one_smul p := Subtype.ext (Prod.ext rfl (one_smul _ _))
  mul_smul A B p := Subtype.ext (Prod.ext rfl (mul_smul A B _))

/-- `O(m) ≅ O(m + 1)_{e₀}` acts on `Sᵐ⁺¹` by `1 ⊕ B ↦ (c, v) ↦ (c, B v)`. -/
instance : MulAction (stabilizer (orthogonalGroup (Fin (m + 1)) ℝ) (sphereBasePoint m))
    (ComplexProdSphere m) :=
  MulAction.compHom _ (stabilizerSphereMulEquiv (n := m)).toMonoidHom

theorem coe_stabilizer_smul_complexProdSphere
    (h : stabilizer (orthogonalGroup (Fin (m + 1)) ℝ) (sphereBasePoint m))
    (p : ComplexProdSphere m) :
    ((h • p : ComplexProdSphere m) : ℂ × EuclideanSpace ℝ (Fin m)) =
      (p.1.1, stabilizerSphereMulEquiv h • p.1.2) :=
  rfl

/-! ### The fibre over `e₀` -/

/-- The equivariant map `W_0^{2n-1} → O(n)/O(n)_{e₀} = Sⁿ⁻¹`, `(z₀, x, y) ↦ y/‖y‖`. -/
def orthBrieskornZeroQuot (w : OrthBrieskorn (m + 1) 0 2) :
    orthogonalGroup (Fin (m + 1)) ℝ ⧸ stabilizer (orthogonalGroup (Fin (m + 1)) ℝ)
      (sphereBasePoint m) :=
  (sphereHomeomorphQuotient m).symm (orthBrieskornZeroDir w)

theorem orthBrieskornZeroQuot_smul (A : orthogonalGroup (Fin (m + 1)) ℝ)
    (w : OrthBrieskorn (m + 1) 0 2) :
    orthBrieskornZeroQuot (A • w) = A • orthBrieskornZeroQuot w := by
  apply (sphereHomeomorphQuotient m).injective
  refine Subtype.ext ?_
  rw [orthBrieskornZeroQuot, Homeomorph.apply_symm_apply, coe_sphereHomeomorphQuotient_smul,
    orthBrieskornZeroQuot, Homeomorph.apply_symm_apply, coe_orthBrieskornZeroDir_smul]

theorem continuous_orthBrieskornZeroQuot : Continuous (orthBrieskornZeroQuot (m := m)) :=
  (sphereHomeomorphQuotient m).symm.continuous.comp continuous_orthBrieskornZeroDir

theorem orthBrieskornZeroQuot_eq_one_iff {w : OrthBrieskorn (m + 1) 0 2} :
    orthBrieskornZeroQuot w = ((1 : orthogonalGroup (Fin (m + 1)) ℝ) :
      orthogonalGroup (Fin (m + 1)) ℝ ⧸ stabilizer (orthogonalGroup (Fin (m + 1)) ℝ)
        (sphereBasePoint m)) ↔
      (orthBrieskornZeroDir w : EuclideanSpace ℝ (Fin (m + 1))) = sphereBasePoint m := by
  rw [orthBrieskornZeroQuot, Homeomorph.symm_apply_eq, Subtype.ext_iff,
    coe_sphereHomeomorphQuotient_mk, one_smul]

/-- The fibre `F = {(z₀, x, y) ∈ W_0^{2n-1} | y/‖y‖ = e₀}`, an `O(n)_{e₀}`-space. -/
abbrev orthBrieskornZeroFiber (m : ℕ) :=
  TwistedProduct.fiberSubMulAction (orthBrieskornZeroQuot (m := m)) orthBrieskornZeroQuot_smul

/-- `ℝᵐ⁺¹ → ℝᵐ`, `(v₀, v₁, …, vₘ) ↦ (v₁, …, vₘ)`. -/
def euclideanTail (v : EuclideanSpace ℝ (Fin (m + 1))) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i => v i.succ

/-- `ℝᵐ → ℝᵐ⁺¹`, `v ↦ (0, v)`. -/
def euclideanConsZero (v : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (Fin.cons 0 v.ofLp)

theorem continuous_euclideanTail : Continuous (euclideanTail (m := m)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    (continuous_apply i.succ).comp (PiLp.continuous_ofLp 2 _))

theorem continuous_euclideanConsZero : Continuous (euclideanConsZero (m := m)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact continuous_const
    · exact (continuous_apply j).comp (PiLp.continuous_ofLp 2 _))

theorem norm_sq_euclideanTail (v : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖euclideanTail v‖ ^ 2 = ‖v‖ ^ 2 - v 0 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp [euclideanTail]

theorem norm_euclideanConsZero (v : EuclideanSpace ℝ (Fin m)) : ‖euclideanConsZero v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp [euclideanConsZero]

theorem euclideanTail_euclideanConsZero (v : EuclideanSpace ℝ (Fin m)) :
    euclideanTail (euclideanConsZero v) = v := by
  ext i
  simp [euclideanTail, euclideanConsZero]

theorem euclideanConsZero_euclideanTail {v : EuclideanSpace ℝ (Fin (m + 1))} (hv : v 0 = 0) :
    euclideanConsZero (euclideanTail v) = v := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [euclideanConsZero, hv]
  · simp [euclideanConsZero, euclideanTail]

theorem inner_euclideanConsZero_sphereBasePoint (v : EuclideanSpace ℝ (Fin m)) :
    ⟪euclideanConsZero v, sphereBasePoint m⟫ = 0 := by
  simp [sphereBasePoint, euclideanConsZero]

theorem euclideanTail_smul_smul (h : stabilizer (orthogonalGroup (Fin (m + 1)) ℝ)
    (sphereBasePoint m)) {v : EuclideanSpace ℝ (Fin (m + 1))} (hv : v 0 = 0) :
    euclideanTail ((h : orthogonalGroup (Fin (m + 1)) ℝ) • v) =
      stabilizerSphereMulEquiv h • euclideanTail v := by
  ext i
  change ((h : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *ᵥ v.ofLp) i.succ =
    ((stabilizerSphereMulEquiv h : Matrix (Fin m) (Fin m) ℝ) *ᵥ (euclideanTail v).ofLp) i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, coe_stabilizerSphereMulEquiv_apply]
  rw [show v.ofLp 0 = v 0 from rfl, hv, mul_zero, zero_add]
  rfl

instance : MulAction (stabilizer (orthogonalGroup (Fin (m + 1)) ℝ) (sphereBasePoint m))
    (orthBrieskornZeroFiber m) :=
  SubMulAction.mulAction _

instance : SMul (stabilizer (orthogonalGroup (Fin (m + 1)) ℝ) (sphereBasePoint m))
    (orthBrieskornZeroFiber m) :=
  (SubMulAction.mulAction _).toSMul

namespace OrthBrieskornZeroFiber

variable (w : orthBrieskornZeroFiber m)

theorem imVec_eq : imVec (w : OrthBrieskorn (m + 1) 0 2).1.2 =
    ‖imVec (w : OrthBrieskorn (m + 1) 0 2).1.2‖ • sphereBasePoint m := by
  have h := orthBrieskornZeroQuot_eq_one_iff.1 w.2
  change ‖imVec (w : OrthBrieskorn (m + 1) 0 2).1.2‖⁻¹ •
    imVec (w : OrthBrieskorn (m + 1) 0 2).1.2 = _ at h
  have h0 := (w : OrthBrieskorn (m + 1) 0 2).norm_imVec_pos.ne'
  calc imVec (w : OrthBrieskorn (m + 1) 0 2).1.2
      = (‖imVec (w : OrthBrieskorn (m + 1) 0 2).1.2‖ *
          ‖imVec (w : OrthBrieskorn (m + 1) 0 2).1.2‖⁻¹) •
          imVec (w : OrthBrieskorn (m + 1) 0 2).1.2 := by rw [mul_inv_cancel₀ h0, one_smul]
    _ = _ := by rw [← smul_smul, h]

theorem reVec_zero : reVec (w : OrthBrieskorn (m + 1) 0 2).1.2 0 = 0 := by
  have h := (w : OrthBrieskorn (m + 1) 0 2).inner_reVec_imVec
  rw [imVec_eq, real_inner_smul_right] at h
  have h0 := (w : OrthBrieskorn (m + 1) 0 2).norm_imVec_pos
  have h1 : ⟪reVec (w : OrthBrieskorn (m + 1) 0 2).1.2, sphereBasePoint m⟫ = 0 :=
    (mul_eq_zero.1 h).resolve_left h0.ne'
  simpa [sphereBasePoint, EuclideanSpace.inner_single_right] using h1

end OrthBrieskornZeroFiber

/-- The map `F → Sⁿ`, `(z₀, x, y) ↦ (z₀, √2 x)`. -/
def orthBrieskornZeroFiberToSphere (w : orthBrieskornZeroFiber m) : ComplexProdSphere m :=
  ⟨((w : OrthBrieskorn (m + 1) 0 2).1.1,
      √2 • euclideanTail (reVec (w : OrthBrieskorn (m + 1) 0 2).1.2)), by
    have h₁ := (w : OrthBrieskorn (m + 1) 0 2).norm_imVec_sq
    have h₂ := (w : OrthBrieskorn (m + 1) 0 2).norm_sq_add_reVec_imVec
    change _ + _ = _
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt zero_le_two,
      norm_sq_euclideanTail, OrthBrieskornZeroFiber.reVec_zero]
    linarith⟩

/-- The map `Sⁿ → F`, `(c, v) ↦ (c, v/√2, √(1 + ‖v‖²/2) e₀)`. -/
def orthBrieskornZeroSphereToFiber (p : ComplexProdSphere m) : orthBrieskornZeroFiber m :=
  ⟨⟨(p.1.1, ofReIm (euclideanConsZero ((√2)⁻¹ • p.1.2))
      (√(1 + ‖p.1.2‖ ^ 2 / 2) • sphereBasePoint m)), by
    have hp : ‖p.1.1‖ ^ 2 + ‖p.1.2‖ ^ 2 = 1 := p.2
    have hs : √(1 + ‖p.1.2‖ ^ 2 / 2) ^ 2 = 1 + ‖p.1.2‖ ^ 2 / 2 := Real.sq_sqrt (by positivity)
    have hx : ‖euclideanConsZero ((√2)⁻¹ • p.1.2)‖ ^ 2 = ‖p.1.2‖ ^ 2 / 2 := by
      rw [norm_euclideanConsZero, norm_smul, mul_pow, norm_inv, Real.norm_eq_abs, abs_of_nonneg
        (Real.sqrt_nonneg 2), inv_pow, Real.sq_sqrt zero_le_two]
      ring
    have hy : ‖√(1 + ‖p.1.2‖ ^ 2 / 2) • sphereBasePoint m‖ ^ 2 = 1 + ‖p.1.2‖ ^ 2 / 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hs]
      simp [sphereBasePoint]
    rw [mem_orthBrieskornSet_zero_iff, reVec_ofReIm, imVec_ofReIm, hx, hy, real_inner_smul_right,
      inner_euclideanConsZero_sphereBasePoint, mul_zero]
    refine ⟨by ring, rfl, by linarith⟩⟩, by
    rw [TwistedProduct.mem_fiberSubMulAction, orthBrieskornZeroQuot_eq_one_iff]
    change ‖imVec (ofReIm _ _)‖⁻¹ • imVec (ofReIm _ _) = _
    rw [imVec_ofReIm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), smul_smul]
    have h1 : 0 < √(1 + ‖p.1.2‖ ^ 2 / 2) := Real.sqrt_pos.2 (by positivity)
    simp [sphereBasePoint, h1.ne']⟩

/-- **The fibre over `e₀` is `Sⁿ`**, `O(n)_{e₀}`-equivariantly. -/
def orthBrieskornZeroFiberHomeomorph : orthBrieskornZeroFiber m ≃ₜ ComplexProdSphere m where
  toFun := orthBrieskornZeroFiberToSphere
  invFun := orthBrieskornZeroSphereToFiber
  left_inv w := by
    refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
    change ofReIm (euclideanConsZero ((√2)⁻¹ • √2 • euclideanTail _)) (√(1 + ‖√2 •
      euclideanTail (reVec (w : OrthBrieskorn (m + 1) 0 2).1.2)‖ ^ 2 / 2) • sphereBasePoint m) =
      (w : OrthBrieskorn (m + 1) 0 2).1.2
    have h2 : (√2)⁻¹ * √2 = 1 := inv_mul_cancel₀ (by positivity)
    rw [smul_smul, h2, one_smul,
      euclideanConsZero_euclideanTail (OrthBrieskornZeroFiber.reVec_zero w),
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt zero_le_two, norm_sq_euclideanTail,
      OrthBrieskornZeroFiber.reVec_zero w]
    have hy := (w : OrthBrieskorn (m + 1) 0 2).norm_imVec_sq
    have : √(1 + 2 * (‖reVec (w : OrthBrieskorn (m + 1) 0 2).1.2‖ ^ 2 - 0 ^ 2) / 2) =
        ‖imVec (w : OrthBrieskorn (m + 1) 0 2).1.2‖ := by
      rw [show 1 + 2 * (‖reVec (w : OrthBrieskorn (m + 1) 0 2).1.2‖ ^ 2 - 0 ^ 2) / 2 =
        ‖imVec (w : OrthBrieskorn (m + 1) 0 2).1.2‖ ^ 2 by rw [hy]; ring,
        Real.sqrt_sq (norm_nonneg _)]
    rw [this, ← OrthBrieskornZeroFiber.imVec_eq, ofReIm_reVec_imVec]
  right_inv p := by
    refine Subtype.ext (Prod.ext rfl ?_)
    change √2 • euclideanTail (reVec (ofReIm _ _)) = p.1.2
    rw [reVec_ofReIm, euclideanTail_euclideanConsZero, smul_smul,
      mul_inv_cancel₀ (by positivity), one_smul]
  continuous_toFun := by
    have hw : Continuous fun w : orthBrieskornZeroFiber m => (w : OrthBrieskorn (m + 1) 0 2).1 :=
      continuous_subtype_val.comp continuous_subtype_val
    have h₁ : Continuous fun w : orthBrieskornZeroFiber m =>
        euclideanTail (reVec (w : OrthBrieskorn (m + 1) 0 2).1.2) :=
      continuous_euclideanTail.comp (continuous_reVec.comp (continuous_snd.comp hw))
    exact Continuous.subtype_mk ((continuous_fst.comp hw).prodMk (h₁.const_smul (√2))) _
  continuous_invFun := by
    have hp : Continuous fun p : ComplexProdSphere m => p.1 := continuous_subtype_val
    have h₀ : Continuous fun p : ComplexProdSphere m => (√2)⁻¹ • p.1.2 := by fun_prop
    have h₁ : Continuous fun p : ComplexProdSphere m => euclideanConsZero ((√2)⁻¹ • p.1.2) :=
      continuous_euclideanConsZero.comp h₀
    have h₂ : Continuous fun p : ComplexProdSphere m =>
        √(1 + ‖p.1.2‖ ^ 2 / 2) • sphereBasePoint m :=
      (Real.continuous_sqrt.comp (continuous_const.add
      (((continuous_norm.comp (continuous_snd.comp hp)).pow 2).div_const 2))).smul continuous_const
    exact Continuous.subtype_mk (Continuous.subtype_mk ((continuous_fst.comp hp).prodMk
      (continuous_ofReIm.comp (h₁.prodMk h₂))) _) _

theorem orthBrieskornZeroFiberHomeomorph_smul
    (h : stabilizer (orthogonalGroup (Fin (m + 1)) ℝ) (sphereBasePoint m))
    (w : orthBrieskornZeroFiber m) :
    orthBrieskornZeroFiberHomeomorph (h • w : orthBrieskornZeroFiber m) =
      (h • orthBrieskornZeroFiberHomeomorph w : ComplexProdSphere m) := by
  refine Subtype.ext (Prod.ext rfl ?_)
  change √2 • euclideanTail (reVec (orthSmul (h : orthogonalGroup (Fin (m + 1)) ℝ)
    (w : OrthBrieskorn (m + 1) 0 2).1.2)) =
    stabilizerSphereMulEquiv h • (√2 • euclideanTail (reVec (w : OrthBrieskorn (m + 1) 0 2).1.2))
  rw [reVec_orthSmul, euclideanTail_smul_smul h (OrthBrieskornZeroFiber.reVec_zero w),
    orthogonalGroup_smul_real_smul]

/-- **`W_0^{2n-1} ≅ O(n) ×_{O(n-1)} Sⁿ` as `O(n)`-spaces** (Bredon, *Introduction to Compact
Transformation Groups*, Exercise V.4 (p. 294), first part), `n = m + 1 ≥ 1`. Here `O(n - 1)` is
the isotropy group `O(n)_{e₀}` of `e₀`, acting on `Sⁿ ⊆ ℂ × ℝⁿ⁻¹` through
`TopComb.stabilizerSphereMulEquiv : O(n)_{e₀} ≅ O(n - 1)`. -/
theorem nonempty_equivariantHomeomorph_orthBrieskornZero :
    ∃ e : OrthBrieskorn (m + 1) 0 2 ≃ₜ
        TwistedProduct (stabilizer (orthogonalGroup (Fin (m + 1)) ℝ) (sphereBasePoint m))
          (ComplexProdSphere m),
      ∀ (A : orthogonalGroup (Fin (m + 1)) ℝ) w, e (A • w) = A • e w := by
  have hH : IsClosed (stabilizer (orthogonalGroup (Fin (m + 1)) ℝ) (sphereBasePoint m) :
      Set (orthogonalGroup (Fin (m + 1)) ℝ)) := by
    have := continuousSMul_orthogonalGroup_euclideanSpace (m + 1)
    exact isClosed_eq (continuous_id.smul continuous_const) continuous_const
  have := continuousSMul_orthogonalGroup_euclideanSpace (m + 1)
  let e₁ := (TwistedProduct.isHomeomorph_twistedSMul_fiber hH _
    continuous_orthBrieskornZeroQuot orthBrieskornZeroQuot_smul).homeomorph _
  let e₂ := TwistedProduct.mapHomeomorph (G := orthogonalGroup (Fin (m + 1)) ℝ)
    orthBrieskornZeroFiberHomeomorph orthBrieskornZeroFiberHomeomorph_smul
  refine ⟨e₁.symm.trans e₂, fun A w => ?_⟩
  change e₂ (e₁.symm (A • w)) = A • e₂ (e₁.symm w)
  have h : e₁.symm (A • w) = A • e₁.symm w := by
    rw [Homeomorph.symm_apply_eq]
    change _ = TwistedProduct.twistedSMul _ (A • e₁.symm w)
    rw [TwistedProduct.twistedSMul_smul]
    change _ = A • e₁ (e₁.symm w)
    rw [Homeomorph.apply_symm_apply]
  rw [h]
  exact TwistedProduct.map_smul _ _ A _

/-! ### The coordinates `(z₀, x, y)`: `TopComb.WZero` -/

/-- **`W_0^{2n-1}` in the coordinates `(z₀, x, y)`**, `zⱼ = xⱼ + i yⱼ`: the homeomorphism with
`TopComb.WZero n`, `O(n)`-equivariant (`TopComb.orthBrieskornZeroWZero_smul`). -/
def orthBrieskornZeroWZero (n : ℕ) : OrthBrieskorn n 0 2 ≃ₜ WZero n where
  toFun w := WZero.mk w.1.1 (reVec w.1.2) (imVec w.1.2) ((mem_wZeroSet_iff _ _ _).2
    ⟨w.inner_reVec_imVec, w.norm_imVec_sq,
      by linarith [w.norm_imVec_sq, w.norm_sq_add_reVec_imVec]⟩)
  invFun p := ⟨(p.z, ofReIm p.x p.y), by
    rw [mem_orthBrieskornSet_zero_iff, reVec_ofReIm, imVec_ofReIm]
    exact ⟨p.norm_y_sq, p.inner_x_y, by linarith [p.norm_y_sq, p.norm_z_sq]⟩⟩
  left_inv w := Subtype.ext (Prod.ext rfl (ofReIm_reVec_imVec _))
  right_inv p := WZero.val_injective (by
    change (p.z, reVec (ofReIm p.x p.y), imVec (ofReIm p.x p.y)) = p.val
    rw [reVec_ofReIm, imVec_ofReIm]
    rfl)
  continuous_toFun := WZero.continuous_mk (continuous_fst.comp continuous_subtype_val)
    (continuous_reVec.comp (continuous_snd.comp continuous_subtype_val))
    (continuous_imVec.comp (continuous_snd.comp continuous_subtype_val)) _
  continuous_invFun := Continuous.subtype_mk (WZero.continuous_z.prodMk
    (continuous_ofReIm.comp (WZero.continuous_x.prodMk WZero.continuous_y))) _

theorem val_orthBrieskornZeroWZero {n : ℕ} (w : OrthBrieskorn n 0 2) :
    (orthBrieskornZeroWZero n w).val = (w.1.1, reVec w.1.2, imVec w.1.2) :=
  rfl

theorem orthBrieskornZeroWZero_smul {n : ℕ} (A : orthogonalGroup (Fin n) ℝ)
    (w : OrthBrieskorn n 0 2) :
    orthBrieskornZeroWZero n (A • w) = A • orthBrieskornZeroWZero n w := by
  apply WZero.val_injective
  change (w.1.1, reVec (orthSmul A w.1.2), imVec (orthSmul A w.1.2)) =
    (w.1.1, A • reVec w.1.2, A • imVec w.1.2)
  rw [reVec_orthSmul, imVec_orthSmul]

theorem orthBrieskornZeroWZero_symm_smul {n : ℕ} (A : orthogonalGroup (Fin n) ℝ) (p : WZero n) :
    (orthBrieskornZeroWZero n).symm (A • p) = A • (orthBrieskornZeroWZero n).symm p := by
  rw [Homeomorph.symm_apply_eq, orthBrieskornZeroWZero_smul, Homeomorph.apply_symm_apply]

/-- **The retraction `(z₀, x, y) ↦ (1, 0, y/‖y‖)`** of `TopComb.WZero n`. -/
def wZeroRetraction (p : WZero (m + 1)) : WZero (m + 1) :=
  orthBrieskornZeroWZero (m + 1)
    (orthBrieskornZeroRetraction ((orthBrieskornZeroWZero (m + 1)).symm p))

theorem val_wZeroRetraction (p : WZero (m + 1)) :
    (wZeroRetraction p).val = (1, 0, ‖p.y‖⁻¹ • p.y) := by
  change (1, reVec (ofReIm 0 _), imVec (ofReIm 0 (‖imVec (ofReIm p.x p.y)‖⁻¹ •
    imVec (ofReIm p.x p.y)))) = _
  rw [reVec_ofReIm, imVec_ofReIm, imVec_ofReIm]

/-- The base point `(1, 0, e₀)` of `TopComb.WZero n`. -/
def wZeroBase (m : ℕ) : WZero (m + 1) :=
  orthBrieskornZeroWZero (m + 1) (orthBrieskornZeroBase m)

theorem val_wZeroBase (m : ℕ) : (wZeroBase m).val = (1, 0, sphereBasePoint m) := by
  change (1, reVec (ofReIm 0 _), imVec (ofReIm 0 _)) = _
  rw [reVec_ofReIm, imVec_ofReIm]

/-- **`(z₀, x, y) ↦ (1, 0, y/‖y‖)` is an equivariant retraction of `W_0^{2n-1}` onto the orbit
of `(1, 0, e₀)`**, in the coordinates `(z₀, x, y)`. -/
theorem isRetraction_wZero :
    Continuous (wZeroRetraction (m := m)) ∧
      (∀ (A : orthogonalGroup (Fin (m + 1)) ℝ) (p : WZero (m + 1)),
        wZeroRetraction (A • p) = A • wZeroRetraction p) ∧
      (∀ p : WZero (m + 1), wZeroRetraction (wZeroRetraction p) = wZeroRetraction p) ∧
      range (wZeroRetraction (m := m)) =
        orbit (orthogonalGroup (Fin (m + 1)) ℝ) (wZeroBase m) := by
  obtain ⟨hc, hs, hi, hr⟩ := isRetraction_orthBrieskornZero (m := m)
  set e := orthBrieskornZeroWZero (m + 1)
  refine ⟨e.continuous.comp (hc.comp e.symm.continuous), fun A p => ?_, fun p => ?_, ?_⟩
  · change e (orthBrieskornZeroRetraction (e.symm (A • p))) =
      A • e (orthBrieskornZeroRetraction (e.symm p))
    rw [orthBrieskornZeroWZero_symm_smul, hs, orthBrieskornZeroWZero_smul]
  · change e (orthBrieskornZeroRetraction (e.symm (e (orthBrieskornZeroRetraction (e.symm p))))) =
      e (orthBrieskornZeroRetraction (e.symm p))
    rw [Homeomorph.symm_apply_apply, hi]
  · ext p
    constructor
    · rintro ⟨p, rfl⟩
      obtain ⟨A, hA⟩ : orthBrieskornZeroRetraction (e.symm p) ∈
          orbit (orthogonalGroup (Fin (m + 1)) ℝ) (orthBrieskornZeroBase m) := hr ▸ mem_range_self _
      refine ⟨A, ?_⟩
      change A • e (orthBrieskornZeroBase m) = e (orthBrieskornZeroRetraction (e.symm p))
      rw [← orthBrieskornZeroWZero_smul]
      exact congrArg e hA
    · rintro ⟨A, rfl⟩
      obtain ⟨w, hw⟩ : A • orthBrieskornZeroBase m ∈ range (orthBrieskornZeroRetraction (m := m)) :=
        hr ▸ mem_orbit _ A
      refine ⟨e w, ?_⟩
      change e (orthBrieskornZeroRetraction (e.symm (e w))) = A • e (orthBrieskornZeroBase m)
      rw [Homeomorph.symm_apply_apply, hw, orthBrieskornZeroWZero_smul]

/-- **`W_0^{2n-1} ≅ O(n) ×_{O(n-1)} Sⁿ` as `O(n)`-spaces**, in the coordinates `(z₀, x, y)`. -/
theorem nonempty_equivariantHomeomorph_wZero :
    ∃ e : WZero (m + 1) ≃ₜ
        TwistedProduct (stabilizer (orthogonalGroup (Fin (m + 1)) ℝ) (sphereBasePoint m))
          (ComplexProdSphere m),
      ∀ (A : orthogonalGroup (Fin (m + 1)) ℝ) p, e (A • p) = A • e p := by
  obtain ⟨e, he⟩ := nonempty_equivariantHomeomorph_orthBrieskornZero (m := m)
  refine ⟨(orthBrieskornZeroWZero (m + 1)).symm.trans e, fun A p => ?_⟩
  change e ((orthBrieskornZeroWZero (m + 1)).symm (A • p)) =
    A • e ((orthBrieskornZeroWZero (m + 1)).symm p)
  rw [orthBrieskornZeroWZero_symm_smul, he]

end TopComb
