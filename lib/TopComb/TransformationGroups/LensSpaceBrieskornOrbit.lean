module

public import TopComb.TransformationGroups.LensSpaceBrieskorn
public import TopComb.TransformationGroups.BrieskornOrthogonal
public import TopComb.TransformationGroups.OrthogonalSpaceOver
public import TopComb.TransformationGroups.OrthogonalSpaceFixed
public import TopComb.TransformationGroups.SigmaSpaceDisk

/-!
# The `O(n)`-space `W_k^{2n-1}` over `D²`

Section V.9 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), pp. 273–276. The Brieskorn variety
`W_k^{2n-1} = {(z₀, z) ∈ ℂ × ℂⁿ | z₀^k + z₁² + ⋯ + zₙ² = 0, |z₀|² + ‖z‖² = 1}`
is an `O(n)`-space, `O(n)` acting on `z` as a subgroup of `U(n)`. More generally
`TopComb.OrthBrieskorn n k r` is the `O(n)`-space cut out by `z₀^k + ∑ zⱼ² = 0` on the sphere
`|z₀|² + ‖z‖² = r`; Exercise V.4 uses `r = 2`.

* `TopComb.orthBrieskornHomeomorph`: `W_k^{2n-1}` is the Brieskorn variety `W_a` of exponents
  `a = (k, 2, …, 2)` (`TopComb.Brieskorn`).
* `TopComb.nonempty_homeomorph_orthBrieskorn_lensSpace`: `W_k^3 ≅ L(k, 1)` for `k ≥ 1`
  (Bredon, Corollary V.9.3).
* `TopComb.OrthBrieskorn.orbitTypeOf_eq_of_eq`, `TopComb.OrthBrieskorn.orbitTypeOf_eq_of_lt`:
  a point `(z₀, z)` with `|∑ zⱼ²| = ∑ |zⱼ|²` and `z ≠ 0` has orbit type `O(n - 1)`, and one with
  `|∑ zⱼ²| < ∑ |zⱼ|²` has orbit type `O(n - 2)`.
* `TopComb.orthBrieskornSpaceOver`: for `n ≥ 2` and `k ≥ 1`, `W_k^{2n-1}` is an `O(n)`-space over
  `D²` with orbit type `O(n - 1)` on `S¹` and `O(n - 2)` on the interior
  (`TopComb.diskOrbitStructure`); the orbit of `(z₀, z)` lies over the point
  `(|z₀| + |z₀|^{k-1}) z₀` of `D²` (`TopComb.orthBrieskornSpaceOver_proj`). By Lemma V.9.1 the
  orbit of `(z₀, z)` is determined by `z₀`, which ranges over `{|z₀|² + |z₀|^k ≤ 1}`.
-/

@[expose] public section

noncomputable section

open Set Function Metric MulAction Complex TauCeti Matrix

open scoped RealInnerProductSpace

namespace TopComb

variable {n : ℕ}

/-! ### The `O(n)`-space -/

/-- The action `A (x + i y) = A x + i A y` of `O(n)` on `ℂⁿ` as a subgroup of `U(n)` (the scoped
instance `TopComb.orthogonalGroupComplexMulAction`, as a function). -/
def orthSmul (A : orthogonalGroup (Fin n) ℝ) (z : EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin n) :=
  ofReIm (A • reVec z) (A • imVec z)

theorem reVec_orthSmul (A : orthogonalGroup (Fin n) ℝ) (z : EuclideanSpace ℂ (Fin n)) :
    reVec (orthSmul A z) = A • reVec z :=
  reVec_ofReIm _ _

theorem imVec_orthSmul (A : orthogonalGroup (Fin n) ℝ) (z : EuclideanSpace ℂ (Fin n)) :
    imVec (orthSmul A z) = A • imVec z :=
  imVec_ofReIm _ _

theorem orthSmul_one (z : EuclideanSpace ℂ (Fin n)) : orthSmul 1 z = z := by
  rw [orthSmul, one_smul, one_smul, ofReIm_reVec_imVec]

theorem orthSmul_mul (A B : orthogonalGroup (Fin n) ℝ) (z : EuclideanSpace ℂ (Fin n)) :
    orthSmul (A * B) z = orthSmul A (orthSmul B z) := by
  rw [orthSmul, orthSmul, reVec_orthSmul, imVec_orthSmul, mul_smul, mul_smul]

theorem orthInvariant_orthSmul (A : orthogonalGroup (Fin n) ℝ) (z : EuclideanSpace ℂ (Fin n)) :
    orthInvariant (orthSmul A z) = orthInvariant z :=
  orthInvariant_smul A z

theorem continuous_orthSmul :
    Continuous fun p : orthogonalGroup (Fin n) ℝ × EuclideanSpace ℂ (Fin n) =>
      orthSmul p.1 p.2 := by
  have := continuousSMul_orthogonalGroup_euclideanSpace n
  exact continuous_ofReIm.comp
    ((continuous_fst.smul (continuous_reVec.comp continuous_snd)).prodMk
      (continuous_fst.smul (continuous_imVec.comp continuous_snd)))

theorem exists_orthSmul_eq_of_orthInvariant_eq {z w : EuclideanSpace ℂ (Fin n)}
    (h : orthInvariant z = orthInvariant w) : ∃ A, orthSmul A z = w := by
  obtain ⟨A, hA⟩ := exists_smul_eq_of_orthInvariant_eq h
  exact ⟨A, hA⟩

theorem norm_orthSmul (A : orthogonalGroup (Fin n) ℝ) (z : EuclideanSpace ℂ (Fin n)) :
    ‖orthSmul A z‖ = ‖z‖ := by
  have h := congrArg Prod.fst (orthInvariant_orthSmul A z)
  simp only [orthInvariant] at h
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, h]

theorem sum_sq_orthSmul (A : orthogonalGroup (Fin n) ℝ) (z : EuclideanSpace ℂ (Fin n)) :
    ∑ j, orthSmul A z j ^ 2 = ∑ j, z j ^ 2 :=
  congrArg Prod.snd (orthInvariant_orthSmul A z)

variable (n) in
/-- The set `{(z₀, z) ∈ ℂ × ℂⁿ | |z₀|² + ‖z‖² = r, z₀^k + ∑ zⱼ² = 0}`. -/
def orthBrieskornSet (k : ℕ) (r : ℝ) : Set (ℂ × EuclideanSpace ℂ (Fin n)) :=
  {p | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = r ∧ p.1 ^ k + ∑ j, p.2 j ^ 2 = 0}

variable (n) in
/-- **The `O(n)`-space `{z₀^k + z₁² + ⋯ + zₙ² = 0, |z₀|² + ‖z‖² = r}`**; for `r = 1` this is
Bredon's `W_k^{2n-1}` (p. 273). -/
abbrev OrthBrieskorn (k : ℕ) (r : ℝ) : Type := ↥(orthBrieskornSet n k r)

namespace OrthBrieskorn

variable {k : ℕ} {r : ℝ}

theorem norm_sq_add (w : OrthBrieskorn n k r) : ‖w.1.1‖ ^ 2 + ‖w.1.2‖ ^ 2 = r := w.2.1

theorem pow_add_sum (w : OrthBrieskorn n k r) : w.1.1 ^ k + ∑ j, w.1.2 j ^ 2 = 0 := w.2.2

/-- `O(n)` acts on the coordinates `z₁, …, zₙ`. -/
instance : MulAction (orthogonalGroup (Fin n) ℝ) (OrthBrieskorn n k r) where
  smul A w := ⟨(w.1.1, orthSmul A w.1.2), by
    rw [norm_orthSmul]; exact w.2.1, by
    rw [sum_sq_orthSmul]; exact w.2.2⟩
  one_smul w := Subtype.ext (Prod.ext rfl (orthSmul_one _))
  mul_smul A B w := Subtype.ext (Prod.ext rfl (orthSmul_mul A B _))

@[simp]
theorem coe_smul (A : orthogonalGroup (Fin n) ℝ) (w : OrthBrieskorn n k r) :
    ((A • w : OrthBrieskorn n k r) : ℂ × EuclideanSpace ℂ (Fin n)) = (w.1.1, orthSmul A w.1.2) :=
  rfl

instance : ContinuousSMul (orthogonalGroup (Fin n) ℝ) (OrthBrieskorn n k r) := by
  refine ⟨Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _⟩
  · exact continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
  · exact continuous_orthSmul.comp (continuous_fst.prodMk
      (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))

theorem isClosed_orthBrieskornSet : IsClosed (orthBrieskornSet n k r) := by
  refine IsClosed.inter (isClosed_eq (by fun_prop) continuous_const)
    (isClosed_eq ?_ continuous_const)
  have h : Continuous fun p : ℂ × EuclideanSpace ℂ (Fin n) => p.2.ofLp :=
    (PiLp.continuous_ofLp 2 _).comp continuous_snd
  fun_prop

theorem isBounded_orthBrieskornSet : Bornology.IsBounded (orthBrieskornSet n k r) := by
  refine isBounded_iff_forall_norm_le.2 ⟨r + 1, fun p hp => ?_⟩
  have h := hp.1
  refine norm_prod_le_iff.2 ⟨?_, ?_⟩ <;>
    nlinarith [norm_nonneg p.1, norm_nonneg p.2, sq_nonneg (‖p.1‖ - 1), sq_nonneg (‖p.2‖ - 1)]

instance : CompactSpace (OrthBrieskorn n k r) :=
  isCompact_iff_compactSpace.1
    (Metric.isCompact_of_isClosed_isBounded isClosed_orthBrieskornSet isBounded_orthBrieskornSet)

theorem mem_stabilizer_iff_orthSmul {w : OrthBrieskorn n k r} {A : orthogonalGroup (Fin n) ℝ} :
    A ∈ stabilizer (orthogonalGroup (Fin n) ℝ) w ↔ orthSmul A w.1.2 = w.1.2 := by
  rw [mem_stabilizer_iff, Subtype.ext_iff, coe_smul, Prod.ext_iff]
  simp

end OrthBrieskorn

/-! ### Orbit types -/

section OrbitTypes

/-- The subgroup `O(n)_x ∩ O(n)_y` fixing two vectors of `ℝⁿ`. -/
def orthPairStabilizer (x y : EuclideanSpace ℝ (Fin n)) : Subgroup (orthogonalGroup (Fin n) ℝ) :=
  stabilizer (orthogonalGroup (Fin n) ℝ) x ⊓ stabilizer (orthogonalGroup (Fin n) ℝ) y

theorem orthogonalGroup_smul_add_smul (A : orthogonalGroup (Fin n) ℝ) (a b : ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) : A • (a • u + b • v) = a • (A • u) + b • (A • v) := by
  apply WithLp.ofLp_injective 2
  rw [ofLp_orthogonalGroup_smul]
  change _ = a • (A • u).ofLp + b • (A • v).ofLp
  rw [ofLp_orthogonalGroup_smul, ofLp_orthogonalGroup_smul]
  change (A : Matrix (Fin n) (Fin n) ℝ) *ᵥ (a • u.ofLp + b • v.ofLp) = _
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]

theorem orthogonalGroup_smul_real_smul (A : orthogonalGroup (Fin n) ℝ) (a : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) : A • (a • u) = a • (A • u) := by
  simpa using orthogonalGroup_smul_add_smul A a 0 u u

theorem stabilizer_le_stabilizer_real_smul (a : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    stabilizer (orthogonalGroup (Fin n) ℝ) u ≤ stabilizer (orthogonalGroup (Fin n) ℝ) (a • u) :=
  fun A hA => by
    rw [mem_stabilizer_iff, orthogonalGroup_smul_real_smul, mem_stabilizer_iff.1 hA]

theorem stabilizer_real_smul_eq {a : ℝ} (ha : a ≠ 0) (u : EuclideanSpace ℝ (Fin n)) :
    stabilizer (orthogonalGroup (Fin n) ℝ) (a • u) = stabilizer (orthogonalGroup (Fin n) ℝ) u := by
  refine le_antisymm (fun A hA => ?_) (stabilizer_le_stabilizer_real_smul a u)
  rw [mem_stabilizer_iff, orthogonalGroup_smul_real_smul] at hA
  exact mem_stabilizer_iff.2 (smul_right_injective _ ha hA)

/-- Conjugate pairs of vectors have conjugate stabilizers. -/
theorem orbitType_orthPairStabilizer_smul (A : orthogonalGroup (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    OrbitType.mk (orthPairStabilizer (A • x) (A • y)) = OrbitType.mk (orthPairStabilizer x y) := by
  rw [orthPairStabilizer, orthPairStabilizer, stabilizer_smul_eq_stabilizer_map_conj,
    stabilizer_smul_eq_stabilizer_map_conj, ← Subgroup.map_inf_eq _ _ _ (MulAut.conj A).injective,
    eq_comm, orbitType_mk_eq_mk_iff]
  exact ⟨A, rfl⟩

/-- A pair of vectors with the lengths and inner product of `(x', y')` is conjugate to it. -/
theorem orbitType_orthPairStabilizer_congr {x y x' y' : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ = ‖x'‖) (hy : ‖y‖ = ‖y'‖) (hxy : ⟪x, y⟫ = ⟪x', y'⟫) :
    OrbitType.mk (orthPairStabilizer x y) = OrbitType.mk (orthPairStabilizer x' y') := by
  obtain ⟨L, hLx, hLy⟩ := exists_linearIsometryEquiv_of_norm_inner_eq hx hy hxy
  obtain ⟨A, hA⟩ := exists_orthogonalGroup_smul_eq L
  rw [← hLx, ← hLy, ← hA, ← hA, orbitType_orthPairStabilizer_smul]

theorem orthogonalStabilizer_one_eq (hn : 1 ≤ n) :
    orthogonalStabilizer n 1 =
      stabilizer (orthogonalGroup (Fin n) ℝ) (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)) := by
  ext A
  simp only [orthogonalStabilizer, Subgroup.mem_iInf]
  refine ⟨fun h => h ⟨0, hn⟩ (by simp), fun h i hi => ?_⟩
  rw [show i = ⟨0, hn⟩ from Fin.ext (by simp only; omega)]
  exact h

theorem orthogonalStabilizer_two_eq (hn : 2 ≤ n) :
    orthogonalStabilizer n 2 =
      orthPairStabilizer (EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ))
        (EuclideanSpace.single (⟨1, hn⟩ : Fin n) (1 : ℝ)) := by
  ext A
  simp only [orthogonalStabilizer, orthPairStabilizer, Subgroup.mem_iInf, Subgroup.mem_inf]
  refine ⟨fun h => ⟨h ⟨0, by omega⟩ (by simp), h ⟨1, hn⟩ (by simp)⟩, fun h i hi => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
  · rw [show i = ⟨0, by omega⟩ from Fin.ext (by simp only; omega)]
    exact h.1
  · rw [show i = ⟨1, hn⟩ from Fin.ext hi]
    exact h.2

theorem inner_single_single_of_ne {i j : Fin n} (hij : i ≠ j) :
    ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫ = 0 := by
  simp [hij.symm]

/-- **Two linearly independent vectors have isotropy type `O(n - 2)`.** -/
theorem orbitType_orthPairStabilizer_of_sq_lt (hn : 2 ≤ n) {x y : EuclideanSpace ℝ (Fin n)}
    (h : ⟪x, y⟫ ^ 2 < ‖x‖ ^ 2 * ‖y‖ ^ 2) :
    OrbitType.mk (orthPairStabilizer x y) = OrbitType.mk (orthogonalStabilizer n 2) := by
  set e₀ := EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)
  set e₁ := EuclideanSpace.single (⟨1, hn⟩ : Fin n) (1 : ℝ)
  have h01 : ⟪e₀, e₁⟫ = 0 := inner_single_single_of_ne (by simp [Fin.ext_iff])
  have hx : ‖x‖ ≠ 0 := by
    intro hx
    rw [hx] at h
    nlinarith [sq_nonneg ⟪x, y⟫]
  have hx0 : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
  set b := ⟪x, y⟫ / ‖x‖
  have hb : b ^ 2 < ‖y‖ ^ 2 := by
    rw [div_pow, div_lt_iff₀ (by positivity)]
    linarith
  set c := √(‖y‖ ^ 2 - b ^ 2)
  have hc2 : c ^ 2 = ‖y‖ ^ 2 - b ^ 2 := Real.sq_sqrt (by linarith)
  have hc : c ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  rw [orbitType_orthPairStabilizer_congr (x' := ‖x‖ • e₀) (y' := b • e₀ + c • e₁)]
  · rw [orthogonalStabilizer_two_eq hn, orthPairStabilizer, orthPairStabilizer,
      stabilizer_real_smul_eq hx]
    congr 1
    ext A
    simp only [Subgroup.mem_inf, mem_stabilizer_iff, orthogonalGroup_smul_add_smul]
    constructor
    · rintro ⟨h₀, h₁⟩
      refine ⟨h₀, smul_right_injective _ hc ?_⟩
      rw [h₀] at h₁
      exact add_left_cancel h₁
    · rintro ⟨h₀, h₁⟩
      rw [h₀, h₁]
      exact ⟨rfl, rfl⟩
  · rw [norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_norm]
  · rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_smul_add_smul, he₀, he₁, h01]
    linarith
  · simp only [inner_add_right, real_inner_smul_left, real_inner_smul_right, h01,
      real_inner_self_eq_norm_sq, he₀, b]
    field_simp
    ring

/-- **Two linearly dependent vectors, not both zero, have isotropy type `O(n - 1)`.** -/
theorem orbitType_orthPairStabilizer_of_sq_eq (hn : 1 ≤ n) {x y : EuclideanSpace ℝ (Fin n)}
    (h : ⟪x, y⟫ ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2) (hxy : x ≠ 0 ∨ y ≠ 0) :
    OrbitType.mk (orthPairStabilizer x y) = OrbitType.mk (orthogonalStabilizer n 1) := by
  set e₀ := EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have key : ∀ a b : ℝ, |a| = ‖x‖ → |b| = ‖y‖ → a * b = ⟪x, y⟫ → (a ≠ 0 ∨ b ≠ 0) →
      OrbitType.mk (orthPairStabilizer x y) = OrbitType.mk (orthogonalStabilizer n 1) := by
    intro a b ha hb hab h0
    rw [orbitType_orthPairStabilizer_congr (x' := a • e₀) (y' := b • e₀),
      orthogonalStabilizer_one_eq hn]
    · congr 1
      rcases h0 with h0 | h0
      · rw [orthPairStabilizer, stabilizer_real_smul_eq h0]
        exact inf_eq_left.2 (stabilizer_le_stabilizer_real_smul b e₀)
      · rw [orthPairStabilizer, stabilizer_real_smul_eq h0]
        exact inf_eq_right.2 (stabilizer_le_stabilizer_real_smul a e₀)
    · rw [norm_smul, he₀, mul_one, Real.norm_eq_abs, ha]
    · rw [norm_smul, he₀, mul_one, Real.norm_eq_abs, hb]
    · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, he₀, ← hab]
      ring
  by_cases hx : x = 0
  · subst hx
    refine key 0 ‖y‖ (by simp) (abs_norm y) (by simp) (.inr ?_)
    simpa [norm_eq_zero] using hxy
  · have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
    refine key ‖x‖ (⟪x, y⟫ / ‖x‖) (abs_norm x) ?_ (by field_simp) (.inl hx0.ne')
    rw [← sq_eq_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, div_pow, h]
    field_simp

theorem norm_sq_sum_sq_eq (z : EuclideanSpace ℂ (Fin n)) :
    ‖∑ j, z j ^ 2‖ ^ 2 = (‖reVec z‖ ^ 2 - ‖imVec z‖ ^ 2) ^ 2 + (2 * ⟪reVec z, imVec z⟫) ^ 2 := by
  have h := congrArg Prod.snd (orthInvariant_eq z)
  simp only [orthInvariant] at h
  rw [h, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]

theorem sum_norm_sq_eq (z : EuclideanSpace ℂ (Fin n)) :
    ∑ j, ‖z j‖ ^ 2 = ‖reVec z‖ ^ 2 + ‖imVec z‖ ^ 2 :=
  congrArg Prod.fst (orthInvariant_eq z)

namespace OrthBrieskorn

variable {k : ℕ} {r : ℝ}

theorem stabilizer_eq (w : OrthBrieskorn n k r) :
    stabilizer (orthogonalGroup (Fin n) ℝ) w = orthPairStabilizer (reVec w.1.2) (imVec w.1.2) := by
  ext A
  rw [mem_stabilizer_iff_orthSmul, orthPairStabilizer, Subgroup.mem_inf, mem_stabilizer_iff,
    mem_stabilizer_iff]
  constructor
  · intro h
    exact ⟨by rw [← reVec_orthSmul, h], by rw [← imVec_orthSmul, h]⟩
  · rintro ⟨h₁, h₂⟩
    rw [orthSmul, h₁, h₂, ofReIm_reVec_imVec]

/-- **Orbit type `O(n - 2)`**: a point `(z₀, z)` with `|∑ zⱼ²| < ∑ |zⱼ|²`. -/
theorem orbitTypeOf_eq_of_lt (hn : 2 ≤ n) {w : OrthBrieskorn n k r}
    (h : ‖∑ j, w.1.2 j ^ 2‖ < ∑ j, ‖w.1.2 j‖ ^ 2) :
    orbitTypeOf (orthogonalGroup (Fin n) ℝ) w = OrbitType.mk (orthogonalStabilizer n 2) := by
  rw [orbitTypeOf, stabilizer_eq]
  refine orbitType_orthPairStabilizer_of_sq_lt hn ?_
  have h2 := pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
  rw [norm_sq_sum_sq_eq, sum_norm_sq_eq] at h2
  nlinarith

/-- **Orbit type `O(n - 1)`**: a point `(z₀, z)` with `|∑ zⱼ²| = ∑ |zⱼ|²` and `z ≠ 0`. -/
theorem orbitTypeOf_eq_of_eq (hn : 1 ≤ n) {w : OrthBrieskorn n k r}
    (h : ‖∑ j, w.1.2 j ^ 2‖ = ∑ j, ‖w.1.2 j‖ ^ 2) (hz : w.1.2 ≠ 0) :
    orbitTypeOf (orthogonalGroup (Fin n) ℝ) w = OrbitType.mk (orthogonalStabilizer n 1) := by
  rw [orbitTypeOf, stabilizer_eq]
  refine orbitType_orthPairStabilizer_of_sq_eq hn ?_ ?_
  · have h2 := congrArg (· ^ 2) h
    simp only at h2
    rw [norm_sq_sum_sq_eq, sum_norm_sq_eq] at h2
    nlinarith
  · by_contra hc
    push Not at hc
    exact hz (by rw [← ofReIm_reVec_imVec w.1.2, hc.1, hc.2]; rfl)

end OrthBrieskorn

end OrbitTypes

/-! ### `W_k^{2n-1}` as the Brieskorn variety `W_{(k, 2, …, 2)}` -/

/-- The point `(z₀, z₁, …, zₙ)` of `ℂⁿ⁺¹`. -/
def orthConsVec (p : ℂ × EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.cons p.1 p.2.ofLp)

theorem norm_sq_orthConsVec (p : ℂ × EuclideanSpace ℂ (Fin n)) :
    ‖orthConsVec p‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp [orthConsVec]

theorem sum_orthConsVec (k : ℕ) (p : ℂ × EuclideanSpace ℂ (Fin n)) :
    ∑ i, orthConsVec p i ^ (Fin.cons k (fun _ => 2) : Fin (n + 1) → ℕ) i =
      p.1 ^ k + ∑ j, p.2 j ^ 2 := by
  rw [Fin.sum_univ_succ]
  simp [orthConsVec]

/-- **`W_k^{2n-1}` is the Brieskorn variety of exponents `(k, 2, …, 2)`.** -/
def orthBrieskornHomeomorph (n k : ℕ) :
    OrthBrieskorn n k 1 ≃ₜ Brieskorn (Fin.cons k (fun _ => 2) : Fin (n + 1) → ℕ) where
  toFun w := ⟨orthConsVec w.1, by
    refine ⟨?_, by rw [sum_orthConsVec]; exact w.2.2⟩
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [one_pow, norm_sq_orthConsVec]
    exact w.2.1⟩
  invFun v := ⟨((v : EuclideanSpace ℂ (Fin (n + 1))) 0,
      WithLp.toLp 2 fun j => (v : EuclideanSpace ℂ (Fin (n + 1))) j.succ), by
    have hv : orthConsVec ((v : EuclideanSpace ℂ (Fin (n + 1))) 0,
        WithLp.toLp 2 fun j => (v : EuclideanSpace ℂ (Fin (n + 1))) j.succ) = v := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [orthConsVec]
    refine ⟨?_, ?_⟩
    · rw [← norm_sq_orthConsVec, hv, v.2.1, one_pow]
    · rw [← sum_orthConsVec, hv]
      exact v.2.2⟩
  left_inv w := Subtype.ext (Prod.ext (by simp [orthConsVec]) (by ext j; simp [orthConsVec]))
  right_inv v := Subtype.ext (by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [orthConsVec])
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    refine Fin.cases ?_ (fun j => ?_) i
    · exact continuous_fst.comp continuous_subtype_val
    · exact ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).comp
        (continuous_snd.comp continuous_subtype_val)
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).comp continuous_subtype_val
    · exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j =>
        ((continuous_apply j.succ).comp (PiLp.continuous_ofLp 2 _)).comp continuous_subtype_val)

/-- **`W_k^3 ≅ L(k, 1)`** for `k ≥ 1` (Bredon, *Introduction to Compact Transformation Groups*,
Corollary V.9.3 (p. 275), last assertion). -/
theorem nonempty_homeomorph_orthBrieskorn_lensSpace (k : ℕ) [NeZero k] :
    Nonempty (OrthBrieskorn 2 k 1 ≃ₜ LensSpace k ![1, 1]) := by
  have h : (Fin.cons k (fun _ => 2) : Fin 3 → ℕ) = ![k, 2, 2] := by
    funext i
    fin_cases i <;> rfl
  exact ⟨((orthBrieskornHomeomorph 2 k).trans
    (Homeomorph.setCongr (congrArg Brieskorn.brieskornSet h))).trans
      (lensSpaceHomeomorphBrieskorn k).symm⟩

/-! ### `W_k^{2n-1}` over `D²` -/

section Disk

variable {k : ℕ}

namespace OrthBrieskorn

variable {r : ℝ}

theorem norm_sum_sq (w : OrthBrieskorn n k r) : ‖∑ j, w.1.2 j ^ 2‖ = ‖w.1.1‖ ^ k := by
  rw [eq_neg_of_add_eq_zero_right w.2.2, norm_neg, norm_pow]

theorem sum_norm_sq (w : OrthBrieskorn n k r) : ∑ j, ‖w.1.2 j‖ ^ 2 = r - ‖w.1.1‖ ^ 2 := by
  rw [← EuclideanSpace.norm_sq_eq]
  linarith [w.2.1]

theorem sq_add_pow_le (w : OrthBrieskorn n k r) : ‖w.1.1‖ ^ 2 + ‖w.1.1‖ ^ k ≤ r := by
  have h := orthInvariant_mem w.1.2
  change ‖∑ j, w.1.2 j ^ 2‖ ≤ ∑ j, ‖w.1.2 j‖ ^ 2 at h
  rw [norm_sum_sq, sum_norm_sq] at h
  linarith

theorem snd_ne_zero (hk : 1 ≤ k) (w : OrthBrieskorn n k 1) : w.1.2 ≠ 0 := by
  intro h
  have h1 := w.2.1
  have h2 := norm_sum_sq w
  rw [h, norm_zero] at h1
  simp only [h, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, norm_zero] at h2
  have : ‖w.1.1‖ = 0 := pow_eq_zero_iff (by omega) |>.1 h2.symm
  rw [this] at h1
  norm_num at h1

/-- **The orbit of `(z₀, z)` is determined by `z₀`** (Lemma V.9.1). -/
theorem exists_smul_eq_iff {w w' : OrthBrieskorn n k r} :
    (∃ A : orthogonalGroup (Fin n) ℝ, A • w = w') ↔ w.1.1 = w'.1.1 := by
  constructor
  · rintro ⟨A, rfl⟩
    rfl
  · intro h
    obtain ⟨A, hA⟩ := exists_orthSmul_eq_of_orthInvariant_eq (z := w.1.2) (w := w'.1.2) (by
      refine Prod.ext ?_ ?_
      · change ∑ j, ‖w.1.2 j‖ ^ 2 = ∑ j, ‖w'.1.2 j‖ ^ 2
        rw [sum_norm_sq, sum_norm_sq, h]
      · change ∑ j, w.1.2 j ^ 2 = ∑ j, w'.1.2 j ^ 2
        rw [eq_neg_of_add_eq_zero_right w.2.2, eq_neg_of_add_eq_zero_right w'.2.2, h])
    exact ⟨A, Subtype.ext (Prod.ext h hA)⟩

/-- **Every `z₀` with `|z₀|² + |z₀|^k ≤ r` occurs**, `n ≥ 2` (Lemma V.9.1). -/
theorem exists_fst_eq (hn : 2 ≤ n) {z₀ : ℂ} (h : ‖z₀‖ ^ 2 + ‖z₀‖ ^ k ≤ r) :
    ∃ w : OrthBrieskorn n k r, w.1.1 = z₀ := by
  obtain ⟨z, hz⟩ := exists_orthInvariant_eq (n := n) hn (p := (r - ‖z₀‖ ^ 2, -z₀ ^ k)) (by
    change ‖-z₀ ^ k‖ ≤ r - ‖z₀‖ ^ 2
    rw [norm_neg, norm_pow]
    linarith)
  have h1 : ∑ j, ‖z j‖ ^ 2 = r - ‖z₀‖ ^ 2 := congrArg Prod.fst hz
  have h2 : ∑ j, z j ^ 2 = -z₀ ^ k := congrArg Prod.snd hz
  refine ⟨⟨(z₀, z), ?_, ?_⟩, rfl⟩
  · change ‖z₀‖ ^ 2 + ‖z‖ ^ 2 = r
    rw [EuclideanSpace.norm_sq_eq, h1]
    ring
  · change z₀ ^ k + ∑ j, z j ^ 2 = 0
    rw [h2]
    ring

end OrthBrieskorn

/-- The radial map `z₀ ↦ (|z₀| + |z₀|^{k-1}) z₀` of `ℂ`, of norm `|z₀|² + |z₀|^k` for `k ≥ 1`. -/
def orthRadial (k : ℕ) (z : ℂ) : ℂ := ((‖z‖ + ‖z‖ ^ (k - 1) : ℝ) : ℂ) * z

theorem continuous_orthRadial : Continuous (orthRadial k) := by
  unfold orthRadial
  fun_prop

theorem norm_orthRadial (hk : 1 ≤ k) (z : ℂ) : ‖orthRadial k z‖ = ‖z‖ ^ 2 + ‖z‖ ^ k := by
  rw [orthRadial, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  conv_rhs => rw [← Nat.sub_add_cancel hk]
  ring

theorem strictMonoOn_sq_add_pow (k : ℕ) : StrictMonoOn (fun t : ℝ => t ^ 2 + t ^ k) (Ici 0) := by
  intro s hs t ht hst
  have h1 : s ^ 2 < t ^ 2 := pow_lt_pow_left₀ hst hs two_ne_zero
  have h2 : s ^ k ≤ t ^ k := pow_le_pow_left₀ hs hst.le k
  simp only
  linarith

theorem orthRadial_injective (hk : 1 ≤ k) : Injective (orthRadial k) := by
  intro a b h
  have hn : ‖a‖ = ‖b‖ := (strictMonoOn_sq_add_pow k).injOn (norm_nonneg a) (norm_nonneg b) (by
    have := congrArg norm h
    rwa [norm_orthRadial hk, norm_orthRadial hk] at this)
  rw [orthRadial, orthRadial, hn] at h
  by_cases hb : ‖b‖ = 0
  · rw [norm_eq_zero.1 hb, norm_eq_zero.1 (hn.trans hb)]
  · have hb0 : 0 < ‖b‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hb)
    refine mul_left_cancel₀ ?_ h
    exact_mod_cast (by positivity : (‖b‖ + ‖b‖ ^ (k - 1)) ≠ 0)

theorem exists_orthRadial_eq (hk : 1 ≤ k) {y : ℂ} (hy : ‖y‖ ≤ 1) :
    ∃ z, orthRadial k z = y ∧ ‖z‖ ^ 2 + ‖z‖ ^ k = ‖y‖ := by
  obtain ⟨t, ⟨ht0, -⟩, ht⟩ : ∃ t ∈ Icc (0 : ℝ) 1, t ^ 2 + t ^ k = ‖y‖ :=
    intermediate_value_Icc (zero_le_one' ℝ) (f := fun t : ℝ => t ^ 2 + t ^ k)
      (by fun_prop : Continuous fun t : ℝ => t ^ 2 + t ^ k).continuousOn
      ⟨by simp [zero_pow (by omega : k ≠ 0)], by norm_num; linarith⟩
  by_cases hy0 : y = 0
  · refine ⟨0, by simp [orthRadial, hy0], ?_⟩
    simp [zero_pow (by omega : k ≠ 0), hy0]
  · have hy1 : 0 < ‖y‖ := norm_pos_iff.2 hy0
    have hz : ‖((t / ‖y‖ : ℝ) : ℂ) * y‖ = t := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        div_mul_cancel₀ _ hy1.ne']
    refine ⟨((t / ‖y‖ : ℝ) : ℂ) * y, ?_, by rw [hz, ht]⟩
    have hk' : t ^ k = t ^ (k - 1) * t := by rw [← pow_succ, Nat.sub_add_cancel hk]
    have h1 : (t + t ^ (k - 1)) * (t / ‖y‖) = 1 := by
      field_simp
      rw [← ht, hk']
      ring
    rw [orthRadial, hz, ← mul_assoc, ← Complex.ofReal_mul, h1, Complex.ofReal_one, one_mul]

/-- The orbit map `W_k^{2n-1} → D²`, `(z₀, z) ↦ (|z₀| + |z₀|^{k-1}) z₀`. -/
def orthBrieskornDiskMap (hk : 1 ≤ k) (w : OrthBrieskorn n k 1) : closedBall (0 : ℂ) 1 :=
  ⟨orthRadial k w.1.1, by
    rw [mem_closedBall_zero_iff, norm_orthRadial hk]
    exact w.sq_add_pow_le⟩

theorem continuous_orthBrieskornDiskMap (hk : 1 ≤ k) :
    Continuous (orthBrieskornDiskMap (n := n) hk) :=
  (continuous_orthRadial.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _

/-- **`W_k^{2n-1}/O(n) ≅ D²`** for `n ≥ 2` and `k ≥ 1`. -/
def orthBrieskornOrbitHomeomorph (hn : 2 ≤ n) (hk : 1 ≤ k) :
    orbitRel.Quotient (orthogonalGroup (Fin n) ℝ) (OrthBrieskorn n k 1) ≃ₜ
      closedBall (0 : ℂ) 1 := by
  let f : orbitRel.Quotient (orthogonalGroup (Fin n) ℝ) (OrthBrieskorn n k 1) →
      closedBall (0 : ℂ) 1 :=
    Quotient.lift (orthBrieskornDiskMap hk) fun a b hab => by
      obtain ⟨A, hA⟩ := mem_orbit_iff.1 (orbitRel_apply.1 hab)
      rw [← hA]
      rfl
  have hf : Bijective f := by
    refine ⟨fun x y hxy => ?_, fun y => ?_⟩
    · induction x using Quotient.inductionOn with | h a => ?_
      induction y using Quotient.inductionOn with | h b => ?_
      have h : a.1.1 = b.1.1 :=
        orthRadial_injective hk (congrArg Subtype.val hxy : orthRadial k a.1.1 = _)
      obtain ⟨A, hA⟩ := OrthBrieskorn.exists_smul_eq_iff.2 h.symm
      exact Quotient.sound (orbitRel_apply.2 ⟨A, hA⟩)
    · obtain ⟨z, hz, hz'⟩ := exists_orthRadial_eq hk (mem_closedBall_zero_iff.1 y.2)
      obtain ⟨w, rfl⟩ := OrthBrieskorn.exists_fst_eq (n := n) (k := k) (r := 1) hn
        (hz'.trans_le (mem_closedBall_zero_iff.1 y.2))
      exact ⟨Quotient.mk _ w, Subtype.ext hz⟩
  exact (continuous_orthBrieskornDiskMap hk).quotient_lift _ |>.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective f hf)

theorem orthBrieskornOrbitHomeomorph_mk (hn : 2 ≤ n) (hk : 1 ≤ k) (w : OrthBrieskorn n k 1) :
    (orthBrieskornOrbitHomeomorph hn hk (Quotient.mk _ w) : ℂ) = orthRadial k w.1.1 :=
  rfl

/-- **`W_k^{2n-1}` is an `O(n)`-space over `D²`** (Bredon, *Introduction to Compact
Transformation Groups*, pp. 274–275): for `n ≥ 2` and `k ≥ 1`, the orbit space is `D²`, with
orbit type `O(n - 1)` over the boundary circle and `O(n - 2)` over the interior. -/
def orthBrieskornSpaceOver (hn : 2 ≤ n) (hk : 1 ≤ k) :
    SpaceOver (diskOrbitStructure n) (OrthBrieskorn n k 1) where
  homeo := orthBrieskornOrbitHomeomorph hn hk
  orbitStructure_homeo q := by
    induction q using Quotient.inductionOn with | h w => ?_
    rw [orbitStructure_mk, diskOrbitStructure, orthBrieskornOrbitHomeomorph_mk,
      norm_orthRadial hk]
    have hle := w.sq_add_pow_le
    have e1 := w.norm_sum_sq
    have e2 := w.sum_norm_sq
    split_ifs with h
    · exact (OrthBrieskorn.orbitTypeOf_eq_of_eq (by omega) (by rw [e1, e2]; linarith)
        (w.snd_ne_zero hk)).symm
    · exact (OrthBrieskorn.orbitTypeOf_eq_of_lt hn (by rw [e1, e2]; contrapose! h; linarith)).symm

theorem orthBrieskornSpaceOver_proj (hn : 2 ≤ n) (hk : 1 ≤ k) (w : OrthBrieskorn n k 1) :
    ((orthBrieskornSpaceOver hn hk).proj w : ℂ) = orthRadial k w.1.1 :=
  rfl

end Disk

end TopComb
