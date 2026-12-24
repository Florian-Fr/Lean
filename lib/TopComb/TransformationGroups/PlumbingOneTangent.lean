module

public import TopComb.TransformationGroups.LensClassificationTheorem

/-!
# The unit tangent sphere bundle of `Sⁿ` as an `O(n)`-space over `D²`

Section V.8 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), pp. 267–272. The boundary `∂P^{2n}(A_1)` of the plumbing of a single copy of the tangent
disk bundle of `Sⁿ` is the unit tangent sphere bundle
`V_{n+1,2} = {(u, v) ∈ Sⁿ × Sⁿ | u ⊥ v}` of orthonormal `2`-frames in `ℝⁿ⁺¹`, on which
`O(n) ⊆ O(n + 1)` acts diagonally (Bredon, p. 271).

* `TopComb.UnitTangentSphere n`: the pairs `((a, x), (b, y))` of unit vectors of `ℝ × ℝⁿ` with
  `a b + ⟪x, y⟫ = 0`, with `O(n)` acting by `A((a, x), (b, y)) = ((a, A x), (b, A y))`.
* `TopComb.UnitTangentSphere.brieskornEquiv`: `V_{n+1,2} ≅ W_2^{2n-1}` as `O(n)`-spaces, by
  `(u, v) ↦ (u + i v)/√2`; the Brieskorn variety `z₀² + z₁² + ⋯ + zₙ² = 0` of the unit sphere is
  the set of `(u + i v)/√2` with `(u, v)` orthonormal.
* `TopComb.SpaceOver.comap`: a `G`-space over `X` pulled back along an equivalence of
  `G`-spaces.
* `TopComb.unitTangentSphereSpaceOver`: `V_{n+1,2}` as an `O(n)`-space over `D²`, the orbit of
  `((a, x), (b, y))` lying over `|a + i b| (a + i b)`.
* `TopComb.sigmaSpaceOver_equivalent_unitTangentSphereSpaceOver`: `Σ_2^{2n-1} ≈ V_{n+1,2}` over
  `D²`, from Theorem V.9.2.
* `TopComb.nonempty_addEquiv_singularH₁_unitTangentSphere`: `H₁` of the fixed set of `O(n - 2)`
  in `V_{n+1,2}` is `ℤ₂`.
-/

@[expose] public section

noncomputable section

open Set MulAction Matrix Complex

open scoped RealInnerProductSpace

namespace TopComb

/-! ### Pulling back a `G`-space over `X` along an equivalence -/

section Comap

variable {G : Type*} [Group G] {X : Type*} [TopologicalSpace X] {σ : X → OrbitType G}
  {W W' : Type*} [TopologicalSpace W] [MulAction G W] [TopologicalSpace W'] [MulAction G W']

/-- **The homeomorphism of orbit spaces induced by an equivalence of `G`-spaces.** -/
def equivariantOrbitHomeomorph (θ : EquivariantHomeomorph G W W') :
    orbitRel.Quotient G W ≃ₜ orbitRel.Quotient G W' where
  toFun := orbitSpaceMap θ θ.map_smul
  invFun := orbitSpaceMap θ.symm θ.symm.map_smul
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h w => exact congrArg (Quotient.mk _) (θ.symm_apply_apply w)
  right_inv q := by
    induction q using Quotient.inductionOn with
    | h w => exact congrArg (Quotient.mk _) (θ.toHomeomorph.apply_symm_apply w)
  continuous_toFun := continuous_orbitSpaceMap θ.continuous _
  continuous_invFun := continuous_orbitSpaceMap θ.symm.continuous _

/-- **An equivalence of `G`-spaces preserves isotropy groups.** -/
theorem stabilizer_equivariantHomeomorph (θ : EquivariantHomeomorph G W W') (w : W) :
    stabilizer G (θ w) = stabilizer G w := by
  refine le_antisymm ?_ (stabilizer_le_stabilizer_apply θ.map_smul w)
  have h := stabilizer_le_stabilizer_apply θ.symm.map_smul (θ w)
  rwa [θ.symm_apply_apply] at h

/-- **A `G`-space over `X` pulled back along an equivalence of `G`-spaces** `θ : W ≅ W'`: the
projection of `W` is that of `W'` composed with `θ`. -/
def SpaceOver.comap (s : SpaceOver σ W') (θ : EquivariantHomeomorph G W W') : SpaceOver σ W where
  homeo := (equivariantOrbitHomeomorph θ).trans s.homeo
  orbitStructure_homeo q := by
    induction q using Quotient.inductionOn with | h w => ?_
    change σ (s.homeo (Quotient.mk _ (θ w))) = _
    rw [s.orbitStructure_homeo, orbitStructure_mk, orbitStructure_mk, orbitTypeOf, orbitTypeOf,
      stabilizer_equivariantHomeomorph]

theorem SpaceOver.comap_proj (s : SpaceOver σ W') (θ : EquivariantHomeomorph G W W') (w : W) :
    (s.comap θ).proj w = s.proj (θ w) :=
  rfl

/-- **The pull-back is equivalent over `X` to the original `G`-space.** -/
theorem SpaceOver.comap_equivalent (s : SpaceOver σ W') (θ : EquivariantHomeomorph G W W') :
    (s.comap θ).Equivalent s :=
  ⟨θ, fun _ => rfl⟩

end Comap

/-! ### The unit tangent sphere bundle -/

variable {n : ℕ}

variable (n) in
/-- The pairs `((a, x), (b, y))` of unit vectors of `ℝ × ℝⁿ = ℝⁿ⁺¹` with
`a b + ⟪x, y⟫ = 0`. -/
def unitTangentSphereSet : Set ((ℝ × EuclideanSpace ℝ (Fin n)) × (ℝ × EuclideanSpace ℝ (Fin n))) :=
  {p | p.1.1 ^ 2 + ‖p.1.2‖ ^ 2 = 1 ∧ p.2.1 ^ 2 + ‖p.2.2‖ ^ 2 = 1 ∧
    p.1.1 * p.2.1 + ⟪p.1.2, p.2.2⟫ = 0}

variable (n) in
/-- **The unit tangent sphere bundle of `Sⁿ`** (Bredon, p. 271), the Stiefel manifold `V_{n+1,2}`
of orthonormal `2`-frames `(u, v)` in `ℝⁿ⁺¹ = ℝ × ℝⁿ`: `u ∈ Sⁿ` and `v` a unit tangent vector of
`Sⁿ` at `u`. -/
abbrev UnitTangentSphere : Type := ↥(unitTangentSphereSet n)

namespace UnitTangentSphere

theorem fst_sq_add (p : UnitTangentSphere n) : p.1.1.1 ^ 2 + ‖p.1.1.2‖ ^ 2 = 1 := p.2.1

theorem snd_sq_add (p : UnitTangentSphere n) : p.1.2.1 ^ 2 + ‖p.1.2.2‖ ^ 2 = 1 := p.2.2.1

theorem mul_add_inner (p : UnitTangentSphere n) : p.1.1.1 * p.1.2.1 + ⟪p.1.1.2, p.1.2.2⟫ = 0 :=
  p.2.2.2

/-- **The action of `O(n) ⊆ O(n + 1)`** (Bredon, p. 268): `O(n)` acts on the last `n`
coordinates of both vectors of the frame. -/
instance : MulAction (orthogonalGroup (Fin n) ℝ) (UnitTangentSphere n) where
  smul A p := ⟨((p.1.1.1, A • p.1.1.2), (p.1.2.1, A • p.1.2.2)), by
    refine ⟨?_, ?_, ?_⟩
    · rw [norm_orthogonalGroup_smul]; exact p.fst_sq_add
    · rw [norm_orthogonalGroup_smul]; exact p.snd_sq_add
    · rw [inner_orthogonalGroup_smul]; exact p.mul_add_inner⟩
  one_smul p := Subtype.ext <| by
    change ((p.1.1.1, (1 : orthogonalGroup (Fin n) ℝ) • p.1.1.2),
      (p.1.2.1, (1 : orthogonalGroup (Fin n) ℝ) • p.1.2.2)) = p.1
    rw [one_smul, one_smul]
  mul_smul A B p := Subtype.ext <| by
    change ((p.1.1.1, (A * B) • p.1.1.2), (p.1.2.1, (A * B) • p.1.2.2)) =
      ((p.1.1.1, A • B • p.1.1.2), (p.1.2.1, A • B • p.1.2.2))
    rw [mul_smul, mul_smul]

@[simp]
theorem coe_smul (A : orthogonalGroup (Fin n) ℝ) (p : UnitTangentSphere n) :
    ((A • p : UnitTangentSphere n) : (ℝ × EuclideanSpace ℝ (Fin n)) × _) =
      ((p.1.1.1, A • p.1.1.2), (p.1.2.1, A • p.1.2.2)) :=
  rfl

instance : ContinuousSMul (orthogonalGroup (Fin n) ℝ) (UnitTangentSphere n) := by
  have := continuousSMul_orthogonalGroup_euclideanSpace n
  have h1 : Continuous fun q : orthogonalGroup (Fin n) ℝ × UnitTangentSphere n => q.2.1.1.1 :=
    by fun_prop
  have h2 : Continuous fun q : orthogonalGroup (Fin n) ℝ × UnitTangentSphere n => q.2.1.2.1 :=
    by fun_prop
  have h3 : Continuous fun q : orthogonalGroup (Fin n) ℝ × UnitTangentSphere n =>
      q.1 • q.2.1.1.2 := continuous_fst.smul (by fun_prop)
  have h4 : Continuous fun q : orthogonalGroup (Fin n) ℝ × UnitTangentSphere n =>
      q.1 • q.2.1.2.2 := continuous_fst.smul (by fun_prop)
  exact ⟨((h1.prodMk h3).prodMk (h2.prodMk h4)).subtype_mk _⟩

theorem isCompact_unitTangentSphereSet : IsCompact (unitTangentSphereSet n) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · refine IsClosed.inter (isClosed_eq (by fun_prop) continuous_const)
      (IsClosed.inter (isClosed_eq (by fun_prop) continuous_const)
        (isClosed_eq (by fun_prop) continuous_const))
  · refine (Metric.isBounded_closedBall (x := 0) (r := 1)).subset fun p hp => ?_
    have h1 : |p.1.1| ≤ 1 :=
      abs_le_one_iff_mul_self_le_one.2 (by nlinarith [hp.1, sq_nonneg ‖p.1.2‖])
    have h2 : ‖p.1.2‖ ≤ 1 := by nlinarith [hp.1, sq_nonneg p.1.1, norm_nonneg p.1.2]
    have h3 : |p.2.1| ≤ 1 :=
      abs_le_one_iff_mul_self_le_one.2 (by nlinarith [hp.2.1, sq_nonneg ‖p.2.2‖])
    have h4 : ‖p.2.2‖ ≤ 1 := by nlinarith [hp.2.1, sq_nonneg p.2.1, norm_nonneg p.2.2]
    rw [mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def, Prod.norm_def, Real.norm_eq_abs,
      Real.norm_eq_abs]
    exact max_le (max_le h1 h2) (max_le h3 h4)

instance : CompactSpace (UnitTangentSphere n) :=
  isCompact_iff_compactSpace.1 isCompact_unitTangentSphereSet

/-! ### `V_{n+1,2} ≅ W_2^{2n-1}` -/

/-- `∑ⱼ (xⱼ + i yⱼ)² = ‖x‖² - ‖y‖² + 2 i ⟪x, y⟫`. -/
theorem sum_sq_ofReIm (x y : EuclideanSpace ℝ (Fin n)) :
    ∑ j, ofReIm x y j ^ 2 = ((‖x‖ ^ 2 - ‖y‖ ^ 2 : ℝ) : ℂ) + ((2 * ⟪x, y⟫ : ℝ) : ℂ) * I := by
  have h := congrArg Prod.snd (orthInvariant_eq (ofReIm x y))
  rwa [reVec_ofReIm, imVec_ofReIm] at h

theorem norm_sq_ofReIm (x y : EuclideanSpace ℝ (Fin n)) :
    ‖ofReIm x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, sum_norm_sq_eq, reVec_ofReIm, imVec_ofReIm]

theorem sqrt_two_inv_sq : (√2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
  rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]

/-- The point `(u + i v)/√2` of `W_2^{2n-1}`. -/
def toBrieskorn (p : UnitTangentSphere n) : OrthBrieskorn n 2 1 :=
  ⟨(⟨(√2)⁻¹ * p.1.1.1, (√2)⁻¹ * p.1.2.1⟩, ofReIm ((√2)⁻¹ • p.1.1.2) ((√2)⁻¹ • p.1.2.2)), by
    have h1 := p.fst_sq_add
    have h2 := p.snd_sq_add
    have h3 := p.mul_add_inner
    have hc := sqrt_two_inv_sq
    refine ⟨?_, ?_⟩
    · rw [norm_sq_ofReIm, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
      nlinarith
    · rw [sum_sq_ofReIm, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs,
        real_inner_smul_left, real_inner_smul_right]
      apply Complex.ext
      · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, sq, Complex.zero_re]
        nlinarith
      · simp only [Complex.add_im, Complex.ofReal_re, Complex.mul_im, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, sq, Complex.zero_im]
        nlinarith⟩

/-- The frame `(√2 Re z, √2 Im z)` of a point `z` of `W_2^{2n-1}`. -/
def ofBrieskorn (w : OrthBrieskorn n 2 1) : UnitTangentSphere n :=
  ⟨((√2 * w.1.1.re, √2 • reVec w.1.2), (√2 * w.1.1.im, √2 • imVec w.1.2)), by
    have h1 := w.norm_sq_add
    have h2 := w.pow_add_sum
    have hs : ∑ j, w.1.2 j ^ 2 = ((‖reVec w.1.2‖ ^ 2 - ‖imVec w.1.2‖ ^ 2 : ℝ) : ℂ) +
        ((2 * ⟪reVec w.1.2, imVec w.1.2⟫ : ℝ) : ℂ) * I :=
      congrArg Prod.snd (orthInvariant_eq w.1.2)
    rw [hs] at h2
    rw [EuclideanSpace.norm_sq_eq, sum_norm_sq_eq, Complex.sq_norm, Complex.normSq_apply] at h1
    have hre := congrArg Complex.re h2
    have him := congrArg Complex.im h2
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, sq, Complex.zero_re, Complex.add_im, Complex.mul_im,
      Complex.zero_im] at hre him
    have hc : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    refine ⟨?_, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.2 two_pos), mul_pow, mul_pow,
        Real.sq_sqrt zero_le_two]
      nlinarith
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.2 two_pos), mul_pow, mul_pow,
        Real.sq_sqrt zero_le_two]
      nlinarith
    · rw [real_inner_smul_left, real_inner_smul_right]
      nlinarith⟩

theorem toBrieskorn_ofBrieskorn (w : OrthBrieskorn n 2 1) : toBrieskorn (ofBrieskorn w) = w := by
  have hc : (√2)⁻¹ * √2 = 1 := inv_mul_cancel₀ (by positivity)
  refine Subtype.ext (Prod.ext (Complex.ext ?_ ?_) ?_)
  · change (√2)⁻¹ * (√2 * w.1.1.re) = _
    rw [← mul_assoc, hc, one_mul]
  · change (√2)⁻¹ * (√2 * w.1.1.im) = _
    rw [← mul_assoc, hc, one_mul]
  · change ofReIm ((√2)⁻¹ • √2 • reVec w.1.2) ((√2)⁻¹ • √2 • imVec w.1.2) = _
    rw [smul_smul, smul_smul, hc, one_smul, one_smul, ofReIm_reVec_imVec]

theorem ofBrieskorn_toBrieskorn (p : UnitTangentSphere n) : ofBrieskorn (toBrieskorn p) = p := by
  have hc : √2 * (√2)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  refine Subtype.ext (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))
  · change √2 * ((√2)⁻¹ * p.1.1.1) = _
    rw [← mul_assoc, hc, one_mul]
  · change √2 • reVec (ofReIm _ _) = _
    rw [reVec_ofReIm, smul_smul, hc, one_smul]
  · change √2 * ((√2)⁻¹ * p.1.2.1) = _
    rw [← mul_assoc, hc, one_mul]
  · change √2 • imVec (ofReIm _ _) = _
    rw [imVec_ofReIm, smul_smul, hc, one_smul]

theorem continuous_toBrieskorn : Continuous (toBrieskorn (n := n)) := by
  refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
  · have h1 : Continuous fun p : UnitTangentSphere n => (√2)⁻¹ * p.1.1.1 := by fun_prop
    have h2 : Continuous fun p : UnitTangentSphere n => (√2)⁻¹ * p.1.2.1 := by fun_prop
    exact Complex.equivRealProdCLM.symm.continuous.comp (h1.prodMk h2)
  · exact continuous_ofReIm.comp (Continuous.prodMk (by fun_prop) (by fun_prop))

theorem continuous_ofBrieskorn : Continuous (ofBrieskorn (n := n)) := by
  have hfst : Continuous fun w : OrthBrieskorn n 2 1 => w.1.1 :=
    continuous_fst.comp continuous_subtype_val
  have hsnd : Continuous fun w : OrthBrieskorn n 2 1 => w.1.2 :=
    continuous_snd.comp continuous_subtype_val
  refine Continuous.subtype_mk (Continuous.prodMk (Continuous.prodMk ?_ ?_)
    (Continuous.prodMk ?_ ?_)) _
  · exact continuous_const.mul (Complex.continuous_re.comp hfst)
  · exact (continuous_const (y := √2)).smul (continuous_reVec.comp hsnd)
  · exact continuous_const.mul (Complex.continuous_im.comp hfst)
  · exact (continuous_const (y := √2)).smul (continuous_imVec.comp hsnd)

theorem toBrieskorn_smul (A : orthogonalGroup (Fin n) ℝ) (p : UnitTangentSphere n) :
    toBrieskorn (A • p) = A • toBrieskorn p := by
  refine Subtype.ext (Prod.ext rfl ?_)
  change ofReIm ((√2)⁻¹ • A • p.1.1.2) ((√2)⁻¹ • A • p.1.2.2) =
    ofReIm (A • reVec (ofReIm _ _)) (A • imVec (ofReIm _ _))
  rw [reVec_ofReIm, imVec_ofReIm, orthogonalGroup_smul_real_smul,
    orthogonalGroup_smul_real_smul]

/-- **`V_{n+1,2} ≅ W_2^{2n-1}` as `O(n)`-spaces**: the frame `(u, v)` goes to `(u + i v)/√2`,
a point of `z₀² + z₁² + ⋯ + zₙ² = 0` on the unit sphere of `ℂⁿ⁺¹`. -/
def brieskornEquiv :
    EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (UnitTangentSphere n) (OrthBrieskorn n 2 1)
    where
  toFun := toBrieskorn
  invFun := ofBrieskorn
  left_inv := ofBrieskorn_toBrieskorn
  right_inv := toBrieskorn_ofBrieskorn
  continuous_toFun := continuous_toBrieskorn
  continuous_invFun := continuous_ofBrieskorn
  map_smul' := toBrieskorn_smul

theorem brieskornEquiv_apply (p : UnitTangentSphere n) : brieskornEquiv p = toBrieskorn p :=
  rfl

end UnitTangentSphere

open UnitTangentSphere

/-! ### `V_{n+1,2}` over `D²` -/

/-- **`V_{n+1,2}` is an `O(n)`-space over `D²`** (Bredon, p. 272): the orbit space is `D²`, with
orbit type `O(n - 1)` over the boundary circle and `O(n - 2)` over the interior, the orbit of
`((a, x), (b, y))` lying over `|a + i b| (a + i b)`. -/
def unitTangentSphereSpaceOver (hn : 2 ≤ n) :
    SpaceOver (diskOrbitStructure n) (UnitTangentSphere n) :=
  (orthBrieskornSpaceOver hn one_le_two).comap brieskornEquiv

theorem unitTangentSphereSpaceOver_proj (hn : 2 ≤ n) (p : UnitTangentSphere n) :
    ((unitTangentSphereSpaceOver hn).proj p : ℂ) =
      (‖(⟨p.1.1.1, p.1.2.1⟩ : ℂ)‖ : ℂ) * ⟨p.1.1.1, p.1.2.1⟩ := by
  rw [unitTangentSphereSpaceOver, SpaceOver.comap_proj, orthBrieskornSpaceOver_proj,
    brieskornEquiv_apply]
  set w : ℂ := ⟨p.1.1.1, p.1.2.1⟩
  have he : (⟨(√2)⁻¹ * p.1.1.1, (√2)⁻¹ * p.1.2.1⟩ : ℂ) = (((√2)⁻¹ : ℝ) : ℂ) * w :=
    Complex.ext (by simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, w]; ring)
      (by simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, w]; ring)
  change (((‖(⟨(√2)⁻¹ * p.1.1.1, (√2)⁻¹ * p.1.2.1⟩ : ℂ)‖ +
    ‖(⟨(√2)⁻¹ * p.1.1.1, (√2)⁻¹ * p.1.2.1⟩ : ℂ)‖ ^ 1 : ℝ)) : ℂ) *
      (⟨(√2)⁻¹ * p.1.1.1, (√2)⁻¹ * p.1.2.1⟩ : ℂ) = _
  rw [he, pow_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 (Real.sqrt_pos.2 two_pos))]
  have hc : (((√2)⁻¹ : ℝ) : ℂ) * (((√2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← sq, sqrt_two_inv_sq]
    push_cast
    ring
  push_cast at hc ⊢
  linear_combination (2 * (‖w‖ : ℂ) * w) * hc

/-- **`Σ_2^{2n-1} ≈ V_{n+1,2}` over `D²`**, from Theorem V.9.2 (`Σ_2 ≈ W_2`). -/
theorem sigmaSpaceOver_equivalent_unitTangentSphereSpaceOver (hn : 2 ≤ n) :
    (sigmaSpaceOver hn (2 : ℕ)).Equivalent (unitTangentSphereSpaceOver hn) :=
  (sigmaSpaceOver_equivalent_orthBrieskornSpaceOver hn one_le_two).trans
    ((SpaceOver.comap_equivalent _ _).symm)

/-- **`V_{n+1,2} ≈ Σ_2^{2n-1}` as `O(n)`-spaces.** -/
theorem nonempty_equivariantHomeomorph_unitTangentSphere_sigmaSpace (hn : 2 ≤ n) :
    Nonempty (EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (UnitTangentSphere n)
      (SigmaSpace n (2 : ℕ))) := by
  obtain ⟨θ, -⟩ := sigmaSpaceOver_equivalent_unitTangentSphereSpaceOver hn
  exact ⟨θ.symm⟩

/-- **`H₁` of the fixed set of `O(n - 2)` in `V_{n+1,2}` is `ℤ₂`**, by Theorem V.6.4 and
`V_{n+1,2} ≈ Σ_2^{2n-1}` over `D²`. -/
theorem nonempty_addEquiv_singularH₁_unitTangentSphere (hn : 2 ≤ n) :
    Nonempty (SingularH₁ (fixedPoints (orthogonalStabilizer n 2) (UnitTangentSphere n)) ≃+
      ZMod 2) := by
  obtain ⟨k, hk, he⟩ := exists_sigmaSpaceOver_equivalent_addEquiv hn (unitTangentSphereSpaceOver hn)
  obtain ⟨k', -, hu⟩ := existsUnique_sigmaSpaceOver_equivalent hn (unitTangentSphereSpaceOver hn)
  have h2 : k = 2 :=
    (hu k hk).trans (hu 2 (sigmaSpaceOver_equivalent_unitTangentSphereSpaceOver hn)).symm
  exact h2 ▸ he

/-- **`V_{3,2} ≈ L(2, 1)`**: the unit tangent sphere bundle of `S²` is the lens space
`L(2, 1) = RP³`. -/
theorem nonempty_homeomorph_unitTangentSphere_lensSpace :
    Nonempty (UnitTangentSphere 2 ≃ₜ TauCeti.LensSpace 2 ![1, 1]) := by
  obtain ⟨e⟩ := nonempty_homeomorph_orthBrieskorn_lensSpace 2
  exact ⟨brieskornEquiv.toHomeomorph.trans e⟩

end TopComb
